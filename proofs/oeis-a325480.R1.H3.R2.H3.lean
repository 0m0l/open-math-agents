import OMAReductions.R_oeis_a325480_R1_H3_R2

/-!
# A325480 at width 36, all 71 seeds

The owner of 2 is at 35. Seed 35 has no layouts. For each other seed we place 5 at every allowable
position, then choose which prime to place next separately in each branch.
The certificates below specify pivots and sets of incompatible ranks.

Based on @parton69's modular sieve, @adammcarter's free-order verifier
in PR #227252 and @jlech42's width-39 adaptation in PR #272765.
The certificates were generated afresh. To reduce checking time we
implement the cofactor loop, rank checks and offset loops by primitive
recursion. The step lemmas recover their original defining equations.
A compact encoding of near-full classes lets us check all 70 nonempty
search trees in one file, without separate range hypotheses.
The verifier checks every decoded class. Children outside the union
of verified masks must still be proved individually.
-/

open private A325480Modular.divisorChoices from OMAReductions.R_oeis_a325480_R1_H3_R2

noncomputable section
namespace A325480Modular
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  candidateMask remainingChoices checkedRanks prepareTest PreparedTest calculateRank
  PreparedTest.mk PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table
  cachedTable readRank compatibleWith remainingGap lowest highest
  from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace Cert

/-- Light check: the pivot rejects every cofactor, whatever the residue mask. -/
def deadAt (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (pivot : ℕ × ℤ) : Bool :=
  (remainingChoices N state pivot.2 unsel).all fun u =>
    (checkedRanks
      (((state.filter (fun a => a.1 != pivot.1)).map
        fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod*u) []
      ((state.filter (fun a => a.1 != pivot.1)).filterMap
        fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))).isNone

theorem foldl_zero {α : Type} (f : ℕ → α → ℕ) (l : List α) (h : ∀ u ∈ l, f 0 u = 0) :
    l.foldl f 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a (List.mem_cons_self ..)]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem candidateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    candidateMask N state pivot (remainingChoices N state pivot.2 unsel) allowed = 0 := by
  unfold candidateMask
  apply foldl_zero
  intro u hu
  have hu' := List.all_eq_true.mp h u hu
  simp only [Option.isNone_iff_eq_none] at hu'
  simp only [hu']
  split <;> simp_all

theorem foldl_kill {α : Type} (g : ℕ → α → ℕ) (hz : ∀ x, g 0 x = 0) (l : List α) (x : α)
    (hx : x ∈ l) (hk : ∀ m, g m x = 0) (a : ℕ) : l.foldl g a = 0 := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hk]
      exact foldl_zero g l (fun u _ => hz u)
    · exact ih hx _

theorem stateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (hp : pivot ∈ state) (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    stateMask N state unsel allowed = 0 := by
  unfold stateMask
  refine foldl_kill _ (fun x => by simp) state pivot hp (fun m => ?_) allowed
  split
  · rfl
  · exact candidateMask_dead h m

theorem siftMask_nil (N : ℕ) (rem : List ℕ) : siftMask N rem [] = [] := by
  induction rem with
  | nil => rfl
  | cons p rem ih => simp [siftMask, nextMaskStates]

theorem siftMask_cons (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N (p :: rem) states = siftMask N rem (nextMaskStates N p rem states) := by
  rw [siftMask]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, siftMask_nil]
  · rfl

theorem nextMaskStates_flat (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    nextMaskStates N p rem states = states.flatMap fun s => nextMaskStates N p rem [s] := by
  simp [nextMaskStates]

theorem siftMask_split (N : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N rem states = [] ↔ ∀ s ∈ states, siftMask N rem [s] = [] := by
  induction rem generalizing states with
  | nil =>
    cases states with
    | nil => simp [siftMask]
    | cons s t =>
      simp only [siftMask]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h s (List.mem_cons_self ..)) (by simp)
  | cons p rem ih =>
    simp only [siftMask_cons]
    rw [ih, nextMaskStates_flat]
    constructor
    · intro h s hs
      rw [ih]
      intro t ht
      exact h t (List.mem_flatMap.mpr ⟨s,hs,ht⟩)
    · intro h t ht
      obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
      exact (ih _).mp (h s hs) t ht

/-- A state is finished: its mask dies, or everything below it dies. -/
def Done (N : ℕ) (rem : List ℕ) (state : List (ℕ × ℤ)) : Prop :=
  ∀ a, stateMask N state rem a = 0 ∨ siftMask N rem [(state,stateMask N state rem a)] = []

def offsets (N : ℕ) : List ℤ := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)

def valid (N : ℕ) (state : List (ℕ × ℤ)) (x : ℤ) : Bool :=
  state.all (fun (_,y) => x != y && (x-y).natAbs < N)

theorem expand_sound {N p : ℕ} {rem : List ℕ} {state : List (ℕ × ℤ)}
    (h : ∀ x ∈ offsets N, valid N state x = true → Done N rem ((p,x) :: state)) (b : ℕ) :
    siftMask N (p :: rem) [(state,b)] = [] := by
  rw [siftMask_cons, siftMask_split]
  intro t ht
  simp only [nextMaskStates, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_filterMap] at ht
  obtain ⟨x,hx,hx2⟩ := ht
  split at hx2
  · rename_i hv
    split at hx2
    · cases hx2
    · rename_i hne
      cases hx2
      rcases h x hx hv b with h0 | h0
      · exact absurd h0 hne
      · exact h0
  · cases hx2

def chkKids (N p : ℕ) (f : List (ℕ × ℤ) → ℕ → Option ℕ) (state : List (ℕ × ℤ)) :
    List ℤ → ℕ → Option ℕ
  | [], c => some c
  | x :: xs, c =>
    if valid N state x then
      match f ((p,x) :: state) c with
      | none => none
      | some c' => chkKids N p f state xs c'
    else chkKids N p f state xs c

def deadIdx (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match state[k]? with
  | some pivot => deadAt N state unsel pivot
  | none => false

def chkNode (N : ℕ) : List ℕ → List (ℕ × ℤ) → ℕ → Option ℕ
  | [], state, c => if c % 16 != 0 && deadIdx N state [] (c % 16 - 1) then some (c / 16) else none
  | p :: rem, state, c =>
    if c % 16 = 0 then chkKids N p (chkNode N rem) state (offsets N) (c / 16)
    else if deadIdx N state (p :: rem) (c % 16 - 1) then some (c / 16) else none

theorem chkKids_sound {N p : ℕ} {f : List (ℕ × ℤ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P s) {state : List (ℕ × ℤ)} :
    ∀ (xs : List ℤ) (c c' : ℕ), chkKids N p f state xs c = some c' →
      ∀ x ∈ xs, valid N state x = true → P ((p,x) :: state)
  | [], _, _, _, x, hx, _ => by cases hx
  | y :: ys, c, c', h, x, hx, hv => by
    rw [chkKids] at h
    by_cases hy : valid N state y = true
    · rw [if_pos hy] at h
      cases hfy : f ((p,y) :: state) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf _ _ _ hfy
        · exact chkKids_sound hf ys c2 c' h x hx hv
    · rw [if_neg hy] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hv hy
      · exact chkKids_sound hf ys c c' h x hx hv

theorem deadIdx_done {N : ℕ} {state : List (ℕ × ℤ)} {rem : List ℕ} {k : ℕ}
    (h : deadIdx N state rem k = true) : Done N rem state := by
  unfold deadIdx at h
  split at h
  · rename_i pivot hk
    exact fun a => Or.inl (stateMask_dead (List.mem_of_getElem? hk) h a)
  · cases h

theorem chkNode_sound (N : ℕ) : ∀ (rem : List ℕ) (state : List (ℕ × ℤ)) (c c' : ℕ),
    chkNode N rem state c = some c' → Done N rem state
  | [], state, c, c', h => by
    rw [chkNode] at h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      exact deadIdx_done hd.2
    · cases h
  | p :: rem, state, c, c', h => by
    rw [chkNode] at h
    split at h
    · exact fun a => Or.inr (expand_sound
        (chkKids_sound (fun s c c' hs => chkNode_sound N rem s c c' hs) _ _ _ h) _)
    · split at h
      · rename_i hd
        exact deadIdx_done hd
      · cases h


def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

def chkRange (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) : Bool :=
  (chkKids N p (chkNode N rem) (seedSt N i)
    ((List.range' lo (hi-lo)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)) c).isSome

/-- Every first-level offset with index in the range leads to a finished state. -/
def Cov (N p : ℕ) (rem : List ℕ) (i lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → valid N (seedSt N i) ((j : ℤ)-((N-1 : ℕ) : ℤ)) = true →
    Done N rem ((p,(j : ℤ)-((N-1 : ℕ) : ℤ)) :: seedSt N i)

theorem Cov.of {N p : ℕ} {rem : List ℕ} {i lo hi c : ℕ}
    (h : chkRange N p rem i lo hi c = true) : Cov N p rem i lo hi := by
  intro j h1 h2 hv
  obtain ⟨c',hc⟩ := Option.isSome_iff_exists.mp h
  exact chkKids_sound (fun s c c' hs => chkNode_sound N rem s c c' hs) _ _ _ hc _
    (List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨h1,by omega⟩,rfl⟩) hv

theorem Cov.app {N p : ℕ} {rem : List ℕ} {i a b c : ℕ}
    (h1 : Cov N p rem i a b) (h2 : Cov N p rem i b c) : Cov N p rem i a c := by
  intro j hl hh hv
  by_cases hj : j < b
  · exact h1 j hl hj hv
  · exact h2 j (Nat.le_of_not_lt hj) hh hv

theorem Cov.seed {N p : ℕ} {rem : List ℕ} {i : ℕ} (hr : ownerRemainder N = p :: rem)
    (h : Cov N p rem i 0 (2*N-1)) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0
  · simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hx, if_false]
    rw [hr, expand_sound (fun x hx hv => ?_)]
    · rfl
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact h j (Nat.zero_le _) (List.mem_range.mp hj) hv

theorem seed_zero {N i : ℕ} (hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]


end Cert

namespace Fast

private abbrev pickB {α : Type} (b : Bool) (y n : α) : α := Bool.rec (motive := fun _ => α) n y b

def inP (q : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight 140132362412 q) 1) 1

def dec (N j : ℕ) : ℤ := (j : ℤ)-((N-1 : ℕ) : ℤ)

def decS (N : ℕ) (a : ℕ × ℕ) : ℕ × ℤ := (a.1,dec N a.2)

def fdist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

def vgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.beq (Nat.mod n q) 0 then Nat.succ (vgo q f (Nat.div n q)) else 0

def vq (q n : ℕ) : ℕ := bif Nat.beq n 0 then 0 else vgo q 7 n

def lgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.ble q n then Nat.succ (lgo q f (Nat.div n q)) else 0

def lg (q n : ℕ) : ℕ := lgo q 7 n

def tup (t : PreparedTest) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,PreparedTest.period t,PreparedTest.table t)

def finv (m q t : ℕ) : ℕ :=
  (fun di => bif Nat.beq (Nat.mod (Nat.mul di t) m) 1 then di else (t.gcdA m % (m : ℤ)).toNat)
    (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m)

def prepK (p g m t : ℕ) : Option PreparedTest :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (PreparedTest.mk g m (t.gcdA m % (m : ℤ)).toNat T tb)

def fprepK (p q g m t : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (g,m,finv m q t,T,tb)

def fprepD (N p q : ℕ) (neg : Bool) (d : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (fun g => (fun m =>
      fprepK p q g m ((fun t0 => bif neg then Nat.mod (Nat.sub m t0) m else t0) (Nat.mod (Nat.div d g) m)))
    (Nat.div (Nat.pow q (Nat.succ (lg q (Nat.sub N 1)))) g)) (Nat.pow q (vq q d))

def frank (c f m di T tb : ℕ) : ℕ :=
  (fun ir => bif Nat.blt ir T then Nat.mod (Nat.sub T ir) T else T)
    (Nat.mod (Nat.shiftRight tb (Nat.mul 11 (Nat.mod (Nat.mul di (Nat.mod (Nat.div c f) m)) m))) 2048)

def fcompat (T r : Nat) (ks : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ ih => (fun g => pickB (Nat.beq (Nat.mod r g) (Nat.mod x.2 g)) ih false)
      (Nat.gcd T x.1)) ks

def fcr (c : Nat) (ks : List (Nat × Nat)) (ts : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => List (Nat × Nat) → Bool)
    (fun _ => false)
    (fun t _ ih k =>
      (fun m r => pickB (Nat.blt r m)
        (pickB (fcompat m r k) (ih ((m,r)::k)) true) true)
        t.2.2.2.1 (frank c t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2))
    ts ks

def fallK (g : Nat → Bool) (q e a : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) g
    (fun _ ih x => pickB (g x) (ih (Nat.mul x q)) false) e a

def fall (f : Nat → Bool) (l : List (Nat × Nat)) (a : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) f
    (fun x _ ih => fallK ih x.1 x.2) l a

def flo : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => flo r (bif Nat.ble a j then a else j)

def fhi : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => fhi r (bif Nat.ble j a then a else j)

def fcap (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) : ℕ :=
  Nat.sub (Nat.sub N 1)
    ((fun a b => bif Nat.ble a b then a else b) (Nat.sub jp (flo st jp)) (Nat.sub (fhi st jp) jp))

def fkn (jp : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q,j) :: r => Nat.mul (Nat.pow q (vq q (fdist jp j))) (fkn jp r)

def fguard (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) : Bool :=
  Nat.ble N 40 && st.all (fun a => inP a.1 && Nat.blt a.2 80) && unsel.all inP

def fdeadAt (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) : Bool :=
  bif fguard N st unsel && inP pv.1 && Nat.blt pv.2 80 then
    (fun others =>
      fall (fun c => fcr c [] (others.filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2))) (fkn pv.2 others))
      (st.filter fun a => !(Nat.beq a.1 pv.1))
  else Cert.deadAt N (st.map (decS N)) unsel (decS N pv)

def fvalid (N j : Nat) (s : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih =>
    pickB (Nat.beq j x.2) false (pickB (Nat.blt (fdist j x.2) N) ih false)) s

def fdeadIdx (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match st[k]? with
  | some pv => fdeadAt N st unsel pv
  | none => false

def fkids (N p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid N j st then
      match f ((p,j) :: st) c with
      | none => none
      | some c' => fkids N p f st n (Nat.succ j) c'
    else fkids N p f st n (Nat.succ j) c

def fnode (N : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | [], st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st [] (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | p :: rem, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      fkids N p (fnode N rem) st (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 16)
    else bif fdeadIdx N st (p :: rem) (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

def fRange (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) : Bool :=
  (fkids N p (fnode N rem) [(3,i),(2,Nat.sub N 1)] (Nat.sub hi lo) lo c).isSome


theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

theorem nblt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt]

theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp

theorem inP_lt {q : ℕ} (h : inP q = true) : q < 38 := by
  by_contra hq
  have h38 : 38 ≤ q := by omega
  have h0 : Nat.shiftRight 140132362412 q = 0 := by
    change 140132362412 >>> q = 0
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    calc 140132362412 < 2^38 := by norm_num
      _ ≤ 2^q := Nat.pow_le_pow_right (by norm_num) h38
  rw [inP, h0] at h
  exact absurd h (by decide)

theorem inP_prime {q : ℕ} (h : inP q = true) : q.Prime := by
  have hq := inP_lt h
  interval_cases q <;> first | exact absurd h (by decide) | norm_num

theorem vgo_eq {q : ℕ} (hq : q.Prime) : ∀ (f n : ℕ), n ≠ 0 → n < q^f → vgo q f n = n.factorization q
  | 0, n, h0, h => by
    simp at h; exact absurd h h0
  | f+1, n, h0, h => by
    rw [vgo]
    by_cases hd : q ∣ n
    · have hm : Nat.beq (Nat.mod n q) 0 = true := by
        rw [nbeq, decide_eq_true_eq]; exact Nat.mod_eq_zero_of_dvd hd
      rw [hm, cond_true]
      obtain ⟨k,rfl⟩ := hd
      have hk : k ≠ 0 := by rintro rfl; simp at h0
      have hdiv : Nat.div (q*k) q = k := Nat.mul_div_cancel_left k hq.pos
      have hlt : k < q^f := by
        rw [pow_succ'] at h; exact Nat.lt_of_mul_lt_mul_left h
      rw [hdiv, vgo_eq hq f k hk hlt, Nat.factorization_mul hq.ne_zero hk]
      simp [hq.factorization_self]; omega
    · have hm : Nat.beq (Nat.mod n q) 0 = false := by
        rw [nbeq, decide_eq_false_iff_not]; exact fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [hm, cond_false, Nat.factorization_eq_zero_of_not_dvd hd]

theorem vq_eq {q n : ℕ} (hq : q.Prime) (hn : n < q^7) : vq q n = n.factorization q := by
  unfold vq
  by_cases h0 : n = 0
  · subst h0; simp
  · have : Nat.beq n 0 = false := by rw [nbeq, decide_eq_false_iff_not]; exact h0
    rw [this, cond_false]; exact vgo_eq hq 7 n h0 hn

theorem lgo_eq {q : ℕ} (hq : 1 < q) : ∀ (f n : ℕ), n < q^f → lgo q f n = Nat.log q n
  | 0, n, h => by
    have h0 : n = 0 := by simpa using h
    subst h0; simp [lgo]
  | f+1, n, h => by
    rw [lgo]
    by_cases hle : q ≤ n
    · have hm : Nat.ble q n = true := by rw [nble, decide_eq_true_eq]; exact hle
      rw [hm, cond_true, Nat.log_of_one_lt_of_le hq hle]
      have hlt : n / q < q^f := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at h; exact h)
      show lgo q f (n / q) + 1 = _
      rw [lgo_eq hq f (n / q) hlt]
    · have hm : Nat.ble q n = false := by rw [nble, decide_eq_false_iff_not]; exact hle
      rw [hm, cond_false, Nat.log_of_lt (not_le.mp hle)]

theorem lg_eq {q n : ℕ} (hq : 1 < q) (hn : n < q^7) : lg q n = Nat.log q n := lgo_eq hq 7 n hn

theorem small_lt {q n : ℕ} (hq : 1 < q) (hn : n < 128) : n < q^7 :=
  lt_of_lt_of_le hn (le_trans (by norm_num : 128 ≤ 2^7) (Nat.pow_le_pow_left hq 7))

private theorem pickAnd (a b : Bool) : pickB a b false = (a && b) := by cases a <;> rfl

private theorem pickPass (a b c : Bool) :
    pickB a (pickB b c true) true = (bif a && b then c else true) := by
  cases a <;> cases b <;> rfl

theorem fallKStep (g : Nat → Bool) (q e acc : Nat) :
    fallK g q (e+1) acc = (g acc && fallK g q e (Nat.mul acc q)) :=
  pickAnd (g acc) (fallK g q e (Nat.mul acc q))

theorem fallStep (f : Nat → Bool) (q e : Nat) (rest : List (Nat × Nat)) (acc : Nat) :
    fall f ((q,e)::rest) acc = fallK (fun a => fall f rest a) q e acc := rfl

theorem fcompatStep (T r T2 r2 : Nat) (ks : List (Nat × Nat)) :
    fcompat T r ((T2,r2)::ks) =
      ((fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2) && fcompat T r ks) :=
  pickAnd ((fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2)) (fcompat T r ks)

theorem fcrStep (c : Nat) (known : List (Nat × Nat)) (f m di T tb : Nat)
    (rest : List (Nat × Nat × Nat × Nat × Nat)) :
    fcr c known ((f,m,di,T,tb) :: rest) =
      ((fun r => bif Nat.blt r T && fcompat T r known then fcr c ((T,r) :: known) rest else true)
        (frank c f m di T tb)) :=
  let r := frank c f m di T tb
  pickPass (Nat.blt r T) (fcompat T r known) (fcr c ((T,r) :: known) rest)

theorem fvalidStep (N j q i : Nat) (r : List (Nat × Nat)) :
    fvalid N j ((q,i)::r) = (!(Nat.beq j i) && Nat.blt (fdist j i) N && fvalid N j r) := by
  change pickB (Nat.beq j i) false (pickB (Nat.blt (fdist j i) N) (fvalid N j r) false) = _
  cases Nat.beq j i <;> cases Nat.blt (fdist j i) N <;> rfl

theorem fallK_eq (g : ℕ → Bool) (q : ℕ) : ∀ (e acc : ℕ),
    fallK g q e acc = (List.range (e+1)).all fun k => g (acc * q^k)
  | 0, acc => by change g acc = _; simp
  | e+1, acc => by
    rw [fallKStep, fallK_eq g q e, List.range_succ_eq_map (n := e+1), List.all_cons, List.all_map]
    simp [Function.comp_def, pow_succ', mul_assoc]

theorem dc_nil : A325480Modular.divisorChoices [] = [1] := rfl

theorem dc_cons (p e : ℕ) (rest : List (ℕ × ℕ)) : A325480Modular.divisorChoices ((p,e) :: rest) =
    (List.range (e+1)).flatMap fun k => (A325480Modular.divisorChoices rest).map fun d => p^k*d := by
  rw [A325480Modular.divisorChoices]

theorem fall_eq (f : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
    fall f l acc = (A325480Modular.divisorChoices l).all fun d => f (acc * d)
  | [], acc => by change f acc = _; simp [dc_nil]
  | (q,e) :: rest, acc => by
    rw [fallStep, fallK_eq, dc_cons, List.all_flatMap]
    congr 1; funext k
    rw [fall_eq f rest, List.all_map]
    simp [Function.comp_def, mul_assoc]

theorem fcompat_eq (T r : ℕ) : ∀ known : List (ℕ × ℕ), fcompat T r known = compatibleWith (T,r) known
  | [] => rfl
  | (T2,r2) :: rest => by
    rw [fcompatStep, fcompat_eq T r rest]
    simp only [compatibleWith, List.all_cons, nbeq, nmod]
    congr 1

theorem rank_eq (c : ℕ) (t : PreparedTest) : calculateRank c t = (PreparedTest.period t,
    frank c (PreparedTest.factor t) (PreparedTest.modulus t) (PreparedTest.deltaInverse t)
      (PreparedTest.period t) (PreparedTest.table t)) := by
  unfold calculateRank frank readRank
  simp only [nblt, Bool.cond_eq_ite, decide_eq_true_eq]
  rfl

theorem fcr_eq (c : ℕ) : ∀ (ts : List PreparedTest) (known : List (ℕ × ℕ)),
    fcr c known (ts.map tup) = (checkedRanks c known ts).isNone
  | [], known => by change false = _; simp [checkedRanks]
  | t :: rest, known => by
    show fcr c known ((PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,
      PreparedTest.period t,PreparedTest.table t) :: rest.map tup) = _
    rw [fcrStep, checkedRanks]
    simp only [rank_eq, fcompat_eq, fcr_eq c rest, nblt, Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
    split <;> simp

theorem inv_unique {m t di : ℕ} (hdi : di % m = di) (h : (di * t) % m = 1) :
    (t.gcdA m % (m : ℤ)).toNat = di := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.mod_zero] at h
    have hd1 : di = 1 := Nat.dvd_one.mp (Dvd.intro t h)
    subst hd1
    have ht1 : t = 1 := by simpa using h
    subst ht1
    first | decide | rfl | simp
  · have hdm : di < m := by rw [← hdi]; exact Nat.mod_lt _ hm
    have hm1 : m ≠ 1 := by
      rintro rfl
      rw [Nat.mod_one] at h
      exact absurd h (by decide)
    have hmz : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have ha : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ℤ) = t.gcdA m % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmz)
    have halt : (t.gcdA m % (m : ℤ)).toNat < m := by
      have := Int.emod_lt_of_pos (t.gcdA m) (by exact_mod_cast hm : (0 : ℤ) < (m : ℤ))
      omega
    have h1 : ((di : ZMod m)) * (t : ZMod m) = 1 := by
      have : ((di * t : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        rw [← ZMod.natCast_mod (di * t) m, h]
      simpa using this
    have hcop : Nat.Coprime t m := by
      apply Nat.coprime_of_mul_modEq_one di
      show (t * di) % m = 1 % m
      rw [mul_comm, h, Nat.mod_eq_of_lt (by omega)]
    have h2 : (t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) = 1 := by
      have hb := Nat.gcd_eq_gcd_ab t m
      rw [hcop] at hb
      have hb' := congrArg (fun z : ℤ => (z : ZMod m)) hb
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero, Nat.cast_one, Int.cast_one] at hb'
      have hc : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = ((t.gcdA m : ℤ) : ZMod m) := by
        rw [← Int.cast_natCast, ha, ZMod.intCast_mod]
      rw [hc, ← hb']
    have he : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = (di : ZMod m) := by
      calc (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m)
          = ((di : ZMod m) * (t : ZMod m)) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) := by rw [h1, one_mul]
        _ = (di : ZMod m) * ((t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m)) := by ring
        _ = (di : ZMod m) := by rw [h2, mul_one]
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp he) halt hdm

theorem finv_eq (m q t : ℕ) : finv m q t = (t.gcdA m % (m : ℤ)).toNat := by
  unfold finv
  show (bif Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
    then Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m else _) = _
  cases hc : Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
  · rfl
  · rw [nbeq, decide_eq_true_eq] at hc
    rw [cond_true]
    exact (inv_unique (Nat.mod_mod _ _) hc).symm

theorem fprepK_eq (p q g m t : ℕ) : fprepK p q g m t = (prepK p g m t).map tup := by
  unfold fprepK prepK
  cases cachedTable p m with
  | none => rfl
  | some x =>
    obtain ⟨m',T,tb⟩ := x
    show some (g,m,finv m q t,T,tb) = _
    rw [finv_eq]; rfl

theorem prepareTest_K (N p q : ℕ) (d : ℤ) : prepareTest N p q d =
    prepK p (q^d.natAbs.factorization q) (q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q)
      ((d/((q^d.natAbs.factorization q : ℕ) : ℤ)) %
        ((q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q : ℕ) : ℤ)).toNat := rfl

theorem neg_mod (a M : ℕ) : ((-(a : ℤ)) % (M : ℤ)).toNat = (M - a % M) % M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hle : a % M ≤ M := (Nat.mod_lt a hM).le
    have h1 : (((M - a % M : ℕ)) : ℤ) = (M : ℤ) - (a : ℤ) % (M : ℤ) := by
      rw [Nat.cast_sub hle, Int.natCast_mod]
    have h2 : (-(a : ℤ)) % (M : ℤ) = ((M : ℤ) - (a : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have h3 : -(a : ℤ) - ((M : ℤ) - (a : ℤ) % (M : ℤ)) = (M : ℤ) * (-(1 + (a : ℤ) / (M : ℤ))) := by
        have := Int.emod_add_mul_ediv (a : ℤ) (M : ℤ)
        linarith
      rw [h3, Int.mul_emod_right]
    rw [h2, ← h1, ← Int.natCast_mod, Int.toNat_natCast]

theorem prepareTest_nat {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ)) =
      prepK p (q ^ vq q d) (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
        (bif neg then (q ^ (lg q (N - 1) + 1) / q ^ vq q d - d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) %
            (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
          else d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) := by
  have hna : (bif neg then -(d : ℤ) else (d : ℤ)).natAbs = d := by cases neg <;> simp
  have hGd : q ^ vq q d ∣ d := by
    rw [vq_eq hq (small_lt hq.one_lt hd)]; exact Nat.ordProj_dvd d q
  rw [prepareTest_K, hna, ← vq_eq hq (small_lt hq.one_lt hd),
    ← lg_eq hq.one_lt (small_lt hq.one_lt (by omega : N - 1 < 128))]
  generalize q ^ vq q d = G at hGd ⊢
  generalize q ^ (lg q (N - 1) + 1) / G = M
  congr 1
  cases neg
  · show ((d : ℤ) / (G : ℤ) % (M : ℤ)).toNat = d / G % M
    have : (d : ℤ) / (G : ℤ) % (M : ℤ) = ((d / G % M : ℕ) : ℤ) := by norm_cast
    rw [this, Int.toNat_natCast]
  · show ((-(d : ℤ)) / (G : ℤ) % (M : ℤ)).toNat = (M - d / G % M) % M
    have : (d : ℤ) / (G : ℤ) = ((d / G : ℕ) : ℤ) := by norm_cast
    rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hGd), this, neg_mod]

theorem fprepD_eq {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    fprepD N p q neg d = (prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ))).map tup := by
  rw [prepareTest_nat p neg hq hd hN, ← fprepK_eq]; rfl

theorem flo_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun low w => min low w.2) (dec N a) = dec N (flo st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, flo, ← flo_eq N r]
    congr 1
    show min (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : a ≤ j
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [min_eq_left this]; simp [h]
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [min_eq_right this]; simp [h]

theorem fhi_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun high w => max high w.2) (dec N a) = dec N (fhi st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, fhi, ← fhi_eq N r]
    congr 1
    show max (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : j ≤ a
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [max_eq_left this]; simp [h]
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [max_eq_right this]; simp [h]

theorem fcap_eq (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) :
    remainingGap N (st.map (decS N)) (dec N jp) = fcap N st jp := by
  show N - 1 - min (dec N jp - (st.map (decS N)).foldl (fun low w => min low w.2) (dec N jp)).toNat
      ((st.map (decS N)).foldl (fun high w => max high w.2) (dec N jp) - dec N jp).toNat =
    N - 1 - (bif Nat.ble (jp - flo st jp) (fhi st jp - jp) then jp - flo st jp else fhi st jp - jp)
  rw [flo_eq, fhi_eq]
  have h1 : (dec N jp - dec N (flo st jp)).toNat = jp - flo st jp := by unfold dec; omega
  have h2 : (dec N (fhi st jp) - dec N jp).toNat = fhi st jp - jp := by unfold dec; omega
  rw [h1, h2, nble]
  by_cases h : jp - flo st jp ≤ fhi st jp - jp
  · rw [min_eq_left h]; simp [h]
  · rw [min_eq_right (not_le.mp h).le]; simp [h]

theorem fkn_eq (N jp : ℕ) : ∀ (o : List (ℕ × ℕ)), (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    ((o.map (decS N)).map fun (q,y) => q^(dec N jp - y).natAbs.factorization q).prod = fkn jp o
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons, List.prod_cons, fkn,
      fkn_eq N jp r (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    show q ^ (dec N jp - dec N j).natAbs.factorization q * _ = q ^ vq q (fdist jp j) * _
    have hn : (dec N jp - dec N j).natAbs = fdist jp j := by
      unfold dec; show _ = (jp - j) + (j - jp); omega
    rw [hn, vq_eq hq.1 (small_lt hq.1.one_lt hq.2)]

theorem dsub (N a b : ℕ) : dec N a - dec N b =
    bif Nat.blt a b then -((fdist a b : ℕ) : ℤ) else ((fdist a b : ℕ) : ℤ) := by
  have hf : fdist a b = (a - b) + (b - a) := rfl
  rw [nblt, hf]; unfold dec
  by_cases h : a < b
  · rw [decide_eq_true h, cond_true]; omega
  · rw [decide_eq_false h, cond_false]; omega

theorem ftests_eq {N : ℕ} (p jp : ℕ) (hN : N ≤ 128) : ∀ (o : List (ℕ × ℕ)),
    (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    (o.filterMap fun a => fprepD N p a.1 (Nat.blt jp a.2) (fdist jp a.2)) =
      ((o.map (decS N)).filterMap fun (q,y) => prepareTest N p q (dec N jp - y)).map tup
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    have ih := ftests_eq p jp hN r (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have e : fprepD N p q (Nat.blt jp j) (fdist jp j) =
        (prepareTest N p q (dec N jp - dec N j)).map tup := by
      rw [dsub]; exact fprepD_eq p _ hq.1 hq.2 hN
    simp only [List.map_cons, List.filterMap_cons, ih, decS, e]
    cases prepareTest N p q (dec N jp - dec N j) <;> simp

theorem rc_eq (N : ℕ) (st : List (ℕ × ℤ)) (x : ℤ) (u : List ℕ) : remainingChoices N st x u =
    A325480Modular.divisorChoices (u.map fun q => (q,Nat.log q (remainingGap N st x))) := rfl

theorem deadAt_fast {N : ℕ} {st : List (ℕ × ℕ)} {unsel : List ℕ} {pv : ℕ × ℕ} (hN : N ≤ 40)
    (hst : ∀ a ∈ st, a.1.Prime ∧ a.2 < 80) (hun : ∀ q ∈ unsel, q.Prime) (hp : pv.2 < 80) :
    Cert.deadAt N (st.map (decS N)) unsel (decS N pv) =
      fall (fun c => fcr c [] ((st.filter fun a => !(Nat.beq a.1 pv.1)).filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2)))
        (fkn pv.2 (st.filter fun a => !(Nat.beq a.1 pv.1))) := by
  have hfil : (st.map (decS N)).filter (fun a => a.1 != (decS N pv).1) =
      (st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N) := by
    rw [List.filter_map]; congr 1
    apply List.filter_congr; intro a _
    show (a.1 != pv.1) = !(Nat.beq a.1 pv.1)
    rw [nbeq]; rfl
  have ho : ∀ a ∈ st.filter (fun a => !(Nat.beq a.1 pv.1)), a.1.Prime ∧ fdist pv.2 a.2 < 128 := by
    intro a ha
    have h := hst a (List.mem_filter.mp ha).1
    refine ⟨h.1,?_⟩
    have hf : fdist pv.2 a.2 = (pv.2 - a.2) + (a.2 - pv.2) := rfl
    omega
  have hcap : fcap N st pv.2 < 128 := by
    have : fcap N st pv.2 ≤ N - 1 := Nat.sub_le _ _
    omega
  have hl : (unsel.map fun q => (q,Nat.log q (remainingGap N (st.map (decS N)) (decS N pv).2))) =
      unsel.map fun q => (q,lg q (fcap N st pv.2)) := by
    apply List.map_congr_left; intro q hq
    show (q,Nat.log q (remainingGap N (st.map (decS N)) (dec N pv.2))) = _
    rw [fcap_eq, lg_eq (hun q hq).one_lt (small_lt (hun q hq).one_lt hcap)]
  unfold Cert.deadAt
  rw [rc_eq, hl, hfil, fall_eq]
  show ((A325480Modular.divisorChoices _).all fun u => (checkedRanks
    ((((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).map
      fun (q,y) => q^(dec N pv.2-y).natAbs.factorization q).prod*u) []
    (((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).filterMap
      fun (q,y) => prepareTest N pv.1 q (dec N pv.2-y))).isNone) = _
  rw [fkn_eq N pv.2 _ ho, ftests_eq pv.1 pv.2 (by omega) _ ho]
  simp only [fcr_eq]

theorem fdeadAt_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) :
    fdeadAt N st unsel pv = Cert.deadAt N (st.map (decS N)) unsel (decS N pv) := by
  unfold fdeadAt
  cases hg : (fguard N st unsel && inP pv.1 && Nat.blt pv.2 80)
  · rfl
  · rw [cond_true]
    simp only [fguard, Bool.and_eq_true, List.all_eq_true, nble, nblt, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨hN,hst⟩,hun⟩,hp1⟩,hp2⟩ := hg
    exact (deadAt_fast hN (fun a ha => ⟨inP_prime (hst a ha).1,(hst a ha).2⟩)
      (fun q hq => inP_prime (hun q hq)) hp2).symm

theorem fvalid_eq (N j : ℕ) : ∀ st : List (ℕ × ℕ),
    fvalid N j st = Cert.valid N (st.map (decS N)) (dec N j)
  | [] => rfl
  | (q,i) :: r => by
    rw [fvalidStep, fvalid_eq N j r]
    show _ = ((dec N j != dec N i && decide ((dec N j - dec N i).natAbs < N)) &&
      Cert.valid N (r.map (decS N)) (dec N j))
    have hn : (dec N j - dec N i).natAbs = fdist j i := by
      unfold dec; show _ = (j - i) + (i - j); omega
    have hne : (dec N j != dec N i) = !(Nat.beq j i) := by
      rw [nbeq]; unfold dec
      by_cases h : j = i <;> simp [h]
    rw [hn, hne, nblt]

theorem fdeadIdx_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) :
    fdeadIdx N st unsel k = Cert.deadIdx N (st.map (decS N)) unsel k := by
  unfold fdeadIdx Cert.deadIdx
  rw [List.getElem?_map]
  cases st[k]? with
  | none => rfl
  | some pv => exact fdeadAt_eq N st unsel pv

theorem fkids_eq {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {f' : List (ℕ × ℤ) → ℕ → Option ℕ}
    (hf : ∀ s c, f s c = f' (s.map (decS N)) c) (st : List (ℕ × ℕ)) : ∀ (n j c : ℕ),
    fkids N p f st n j c =
      Cert.chkKids N p f' (st.map (decS N)) ((List.range' j n).map (dec N)) c
  | 0, j, c => rfl
  | n+1, j, c => by
    rw [fkids, List.range'_succ, List.map_cons, Cert.chkKids, fvalid_eq, hf, List.map_cons]
    simp only [← fkids_eq hf st n]
    cases Cert.valid N (st.map (decS N)) (dec N j) <;> rfl

theorem fnode_eq (N : ℕ) : ∀ (rem : List ℕ) (st : List (ℕ × ℕ)) (c : ℕ),
    fnode N rem st c = Cert.chkNode N rem (st.map (decS N)) c
  | [], st, c => by
    have hb : (!(Nat.beq (Nat.mod c 16) 0)) = (c % 16 != 0) := by rw [nbeq]; rfl
    rw [fnode, Cert.chkNode, fdeadIdx_eq, hb, Bool.cond_eq_ite]; rfl
  | p :: rem, st, c => by
    have hk := fkids_eq (N := N) (p := p) (f' := Cert.chkNode N rem)
      (fun s c => fnode_eq N rem s c) st (2*N-1) 0 (c/16)
    have ho : Cert.offsets N = (List.range' 0 (2*N-1)).map (dec N) := by
      unfold Cert.offsets; rw [List.range_eq_range']; rfl
    rw [fnode, Cert.chkNode, fdeadIdx_eq, ho, ← hk, nbeq]
    by_cases h : c % 16 = 0
    · simp only [nmod, h, decide_true, cond_true, if_true]; rfl
    · simp only [nmod, h, decide_false, if_false, Bool.cond_eq_ite]; rfl

theorem fRange_eq (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) :
    fRange N p rem i lo hi c = Cert.chkRange N p rem i lo hi c := by
  unfold fRange Cert.chkRange
  rw [fkids_eq (f' := Cert.chkNode N rem) (fun s c => fnode_eq N rem s c)]
  have hs : ([(3,i),(2,Nat.sub N 1)] : List (ℕ × ℕ)).map (decS N) = Cert.seedSt N i := by
    simp [decS, dec, Cert.seedSt]
  rw [hs]; rfl

theorem cov {N p : ℕ} {rem : List ℕ} {i lo hi c : ℕ} (h : fRange N p rem i lo hi c = true) :
    Cert.Cov N p rem i lo hi := Cert.Cov.of (by rw [← fRange_eq]; exact h)

end Fast

namespace Free
open Cert

/-! ### Rank lists: failing depends only on the set of tests -/

theorem cw_cons (r a : ℕ × ℕ) (k : List (ℕ × ℕ)) : compatibleWith r (a :: k) = true ↔
    r.2 % r.1.gcd a.1 = a.2 % r.1.gcd a.1 ∧ compatibleWith r k = true := by
  unfold compatibleWith
  simp [List.all_cons]

theorem cw_nil (r : ℕ × ℕ) : compatibleWith r [] = true := rfl

theorem cr_some (c : ℕ) : ∀ (ts : List PreparedTest) (k : List (ℕ × ℕ)),
    (checkedRanks c k ts).isSome = true ↔
      (∀ t ∈ ts, (calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true) ∧
      ts.Pairwise (fun t t' => (calculateRank c t').2 % (calculateRank c t').1.gcd (calculateRank c t).1
        = (calculateRank c t).2 % (calculateRank c t').1.gcd (calculateRank c t).1)
  | [], k => by simp [checkedRanks]
  | t :: ts, k => by
    rw [checkedRanks]
    by_cases h : ((calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true)
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = true := by simp [h.1, h.2]
      simp only [hb, if_true]
      rw [cr_some c ts, List.pairwise_cons, List.forall_mem_cons]
      simp only [cw_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h, fun u hu => ⟨(h1 u hu).1, (h1 u hu).2.2⟩⟩, fun u hu => (h1 u hu).2.1, h2⟩
      · rintro ⟨⟨_, h1⟩, h2, h3⟩
        exact ⟨fun u hu => ⟨(h1 u hu).1, h2 u hu, (h1 u hu).2⟩, h3⟩
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = false := by
        rcases not_and_or.mp h with h | h
        · simp [h]
        · simp [h]
      simp only [hb]
      constructor
      · intro hh; simp at hh
      · rintro ⟨h1, _⟩
        exact absurd (h1 t (List.mem_cons_self ..)) h

theorem none_of {α : Type} {o : Option α} (h : o.isSome = true → False) : o.isNone = true := by
  cases o with
  | none => rfl
  | some a => exact (h rfl).elim

theorem not_some {α : Type} {o : Option α} (h : o.isNone = true) : o.isSome = true → False := by
  cases o with
  | none => intro h2; cases h2
  | some a => cases h

theorem cr_none_cons {c : ℕ} {t : PreparedTest} {ts : List PreparedTest}
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] (t :: ts)).isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  exact ⟨fun u hu => ⟨(hs.1 u (List.mem_cons_of_mem _ hu)).1, cw_nil _⟩, (List.pairwise_cons.mp hs.2).2⟩

theorem cr_none_perm {c : ℕ} {ts ts' : List PreparedTest} (hp : ts.Perm ts')
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] ts').isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  refine ⟨fun u hu => hs.1 u (hp.mem_iff.mp hu), ?_⟩
  refine (hp.pairwise_iff ?_).mpr hs.2
  intro a b hab
  rw [Nat.gcd_comm]
  exact hab.symm

/-! ### Cofactor lists -/

theorem mem_dc_cons {p e : ℕ} {l : List (ℕ × ℕ)} {d : ℕ} :
    d ∈ A325480Modular.divisorChoices ((p,e) :: l) ↔
      ∃ k, k ≤ e ∧ ∃ d' ∈ A325480Modular.divisorChoices l, d = p^k*d' := by
  rw [Fast.dc_cons]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩

theorem dc_perm {l l' : List (ℕ × ℕ)} (h : l.Perm l') :
    ∀ d, d ∈ A325480Modular.divisorChoices l → d ∈ A325480Modular.divisorChoices l' := by
  induction h with
  | nil => exact fun d h => h
  | cons a _ ih =>
    obtain ⟨p, e⟩ := a
    intro d hd
    rw [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, hk, d', ih d' hd', rfl⟩
  | swap a b l =>
    obtain ⟨p, e⟩ := a
    obtain ⟨q, f⟩ := b
    intro d hd
    simp only [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', ⟨j, hj, d2, hd2, rfl⟩, rfl⟩ := hd
    exact ⟨j, hj, _, ⟨k, hk, d2, hd2, rfl⟩, Nat.mul_left_comm ..⟩
  | trans _ _ ih1 ih2 => exact fun d hd => ih2 d (ih1 d hd)

theorem dc_mono (e e' : ℕ → ℕ) (h : ∀ q, e' q ≤ e q) : ∀ (U : List ℕ) (d : ℕ),
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e' q)) →
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e q))
  | [], d, hd => hd
  | q :: U, d, hd => by
    rw [List.map_cons, mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, le_trans hk (h q), d', dc_mono e e' h U d' hd', rfl⟩

/-! ### The cap only shrinks, and it bounds the new exponent -/

theorem lowest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    lowest x (a :: S) = lowest (min x a.2) S := rfl

theorem highest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    highest x (a :: S) = highest (max x a.2) S := rfl

theorem lowest_le : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S ≤ x
  | [], x => le_refl x
  | a :: S, x => by rw [lowest_cons]; exact le_trans (lowest_le S _) (min_le_left _ _)

theorem highest_ge : ∀ (S : List (ℕ × ℤ)) (x : ℤ), x ≤ highest x S
  | [], x => le_refl x
  | a :: S, x => by rw [highest_cons]; exact le_trans (le_max_left _ _) (highest_ge S _)

theorem lowest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → lowest x S ≤ lowest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [lowest_cons, lowest_cons]; exact lowest_mono S _ _ (min_le_min h (le_refl _))

theorem highest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → highest x S ≤ highest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [highest_cons, highest_cons]; exact highest_mono S _ _ (max_le_max h (le_refl _))

theorem lowest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S = x ∨ ∃ a ∈ S, lowest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [lowest_cons]
    rcases lowest_mem S (min x b.2) with h | ⟨a, ha, h⟩
    · rcases min_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem highest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), highest x S = x ∨ ∃ a ∈ S, highest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [highest_cons]
    rcases highest_mem S (max x b.2) with h | ⟨a, ha, h⟩
    · rcases max_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem gap_cons (N : ℕ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) (x : ℤ) :
    remainingGap N (a :: S) x ≤ remainingGap N S x := by
  unfold remainingGap
  have h1 : lowest x (a :: S) ≤ lowest x S := by
    rw [lowest_cons]; exact lowest_mono S _ _ (min_le_left _ _)
  have h2 : highest x S ≤ highest x (a :: S) := by
    rw [highest_cons]; exact highest_mono S _ _ (le_max_left _ _)
  have h3 := lowest_le S x
  have h4 := highest_ge S x
  omega

theorem valid_iff {N : ℕ} {S : List (ℕ × ℤ)} {x : ℤ} :
    valid N S x = true ↔ ∀ b ∈ S, x ≠ b.2 ∧ (x - b.2).natAbs < N := by
  unfold valid
  rw [List.all_eq_true]
  constructor
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb

theorem exp_le {N : ℕ} {S : List (ℕ × ℤ)} {pv : ℕ × ℤ} {y : ℤ} (q : ℕ) (hp : pv ∈ S)
    (hv : valid N S y = true) :
    (pv.2 - y).natAbs.factorization q ≤ Nat.log q (remainingGap N S pv.2) := by
  rw [valid_iff] at hv
  have hlo : ∃ b ∈ S, lowest pv.2 S = b.2 := by
    rcases lowest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  have hhi : ∃ b ∈ S, highest pv.2 S = b.2 := by
    rcases highest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  obtain ⟨b1, hb1, e1⟩ := hlo
  obtain ⟨b2, hb2, e2⟩ := hhi
  have h1 := lowest_le S pv.2
  have h2 := highest_ge S pv.2
  have h3 := hv pv hp
  have h4 := hv b1 hb1
  have h5 := hv b2 hb2
  have hn : (pv.2 - y).natAbs ≠ 0 ∧ (pv.2 - y).natAbs ≤ remainingGap N S pv.2 := by
    unfold remainingGap
    omega
  by_cases hq : q.Prime
  · exact Nat.le_log_of_pow_le hq.one_lt (le_trans (Nat.ordProj_le q hn.1) hn.2)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

/-! ### One more prime placed keeps a dead pivot dead -/

theorem dead_step {N : ℕ} {S : List (ℕ × ℤ)} {q : ℕ} {U : List ℕ} {pv : ℕ × ℤ} {y : ℤ}
    (hp : pv ∈ S) (hv : valid N S y = true) (h : deadAt N S (q :: U) pv = true) :
    deadAt N ((q,y) :: S) U pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  rw [Fast.rc_eq] at hu
  have hu2 : u ∈ A325480Modular.divisorChoices
      (U.map fun r => (r, Nat.log r (remainingGap N S pv.2))) :=
    dc_mono _ _ (fun r => Nat.log_mono_right (gap_cons N (q,y) S pv.2)) U u hu
  by_cases hq : (q != pv.1) = true
  · have hm : q ^ (pv.2 - y).natAbs.factorization q * u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨_, exp_le q hp hv, u, hu2, rfl⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq, if_true, List.map_cons, List.prod_cons, List.filterMap_cons]
    rw [show ∀ a b c : ℕ, a * b * c = b * (a * c) from fun a b c => by ring]
    cases prepareTest N pv.1 q (pv.2 - y) with
    | none => exact h0
    | some t => exact cr_none_cons h0
  · have hm : u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨0, Nat.zero_le _, u, hu2, by simp⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq]
    exact h0

theorem dead_perm_unsel {N : ℕ} {S : List (ℕ × ℤ)} {U U' : List ℕ} {pv : ℕ × ℤ} (hU : U.Perm U')
    (h : deadAt N S U pv = true) : deadAt N S U' pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  apply h
  rw [Fast.rc_eq] at hu ⊢
  exact dc_perm (hU.symm.map _) u hu

theorem dead_perm_state {N : ℕ} {L L' : List (ℕ × ℤ)} {pv : ℕ × ℤ} (hL : L.Perm L')
    (h : deadAt N L [] pv = true) : deadAt N L' [] pv = true := by
  unfold deadAt at h ⊢
  have hf := hL.filter (fun a => a.1 != pv.1)
  have hk := (hf.map fun (q,y) => q^(pv.2-y).natAbs.factorization q).prod_eq
  simp only [Fast.rc_eq, List.map_nil, Fast.dc_nil, List.all_cons, List.all_nil, Bool.and_true] at h ⊢
  rw [← hk]
  exact cr_none_perm (hf.filterMap _) h

/-- Pairwise validity of a state. -/
def PV (N : ℕ) (L : List (ℕ × ℤ)) : Prop :=
  L.Pairwise fun a b => a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N

theorem PV_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {x : ℤ} (hS : PV N S)
    (hv : valid N S x = true) : PV N ((p,x) :: S) :=
  List.pairwise_cons.mpr ⟨valid_iff.mp hv, hS⟩

theorem PV_head {N : ℕ} {T S : List (ℕ × ℤ)} {a : ℕ × ℤ} (h : PV N (T ++ a :: S)) :
    valid N S a.2 = true :=
  valid_iff.mpr (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1

theorem dead_ext {N : ℕ} {pv : ℕ × ℤ} : ∀ (T S : List (ℕ × ℤ)), pv ∈ S →
    deadAt N S (T.map Prod.fst) pv = true → PV N (T.reverse ++ S) →
    deadAt N (T.reverse ++ S) [] pv = true
  | [], S, _, h, _ => h
  | (q,y) :: T, S, hp, h, hv => by
    have hv' : PV N (T.reverse ++ (q,y) :: S) := by
      simpa [List.reverse_cons, List.append_assoc] using hv
    have := dead_ext T ((q,y) :: S) (List.mem_cons_of_mem _ hp) (dead_step hp (PV_head hv') h) hv'
    simpa [List.reverse_cons, List.append_assoc] using this

/-! ### Covers -/

/-- Every full valid completion of S by the primes U is dead at some pivot. -/
def Cover (N : ℕ) (S : List (ℕ × ℤ)) (U : List ℕ) : Prop :=
  ∀ T : List (ℕ × ℤ), (T.map Prod.fst).Perm U → (∀ a ∈ T, a.2 ∈ offsets N) → PV N (T ++ S) →
    ∃ pv ∈ T ++ S, deadAt N (T ++ S) [] pv = true

theorem cover_leaf {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {pv : ℕ × ℤ} (hp : pv ∈ S)
    (h : deadAt N S U pv = true) : Cover N S U := by
  intro T hT _ hv
  refine ⟨pv, List.mem_append_right _ hp, ?_⟩
  have h1 : deadAt N S (T.reverse.map Prod.fst) pv = true :=
    dead_perm_unsel (hT.symm.trans ((List.reverse_perm T).symm.map _)) h
  have := dead_ext T.reverse S hp h1 (by rwa [List.reverse_reverse])
  rwa [List.reverse_reverse] at this

theorem cover_branch {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {q : ℕ} {rest : List ℕ}
    (hU : U.Perm (q :: rest))
    (h : ∀ x ∈ offsets N, valid N S x = true → Cover N ((q,x) :: S) rest) : Cover N S U := by
  intro T hT ho hv
  have hq : q ∈ T.map Prod.fst := (hT.trans hU).mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨⟨q', y⟩, ha, hqq⟩ := List.mem_map.mp hq
  simp only at hqq
  subst hqq
  have hpT := List.perm_cons_erase ha
  have hrest : ((T.erase (q',y)).map Prod.fst).Perm rest :=
    List.Perm.cons_inv (((hpT.map Prod.fst).symm.trans (hT.trans hU)))
  have hLL : (T.erase (q',y) ++ (q',y) :: S).Perm (T ++ S) :=
    List.perm_middle.trans (hpT.symm.append_right S)
  have hsym : ∀ {a b : ℕ × ℤ}, (a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N) →
      (b.2 ≠ a.2 ∧ (b.2 - a.2).natAbs < N) := by
    intro a b hab
    exact ⟨fun e => hab.1 e.symm, by omega⟩
  have hv' : PV N (T.erase (q',y) ++ (q',y) :: S) := (hLL.pairwise_iff hsym).mpr hv
  obtain ⟨pv, hpv, hd⟩ := h y (ho _ ha) (PV_head hv') (T.erase (q',y)) hrest
    (fun b hb => ho b (List.mem_of_mem_erase hb)) hv'
  exact ⟨pv, hLL.mem_iff.mp hpv, dead_perm_state hLL hd⟩

theorem cover_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {rem : List ℕ} {x : ℤ}
    (h : Cover N S (p :: rem)) (hx : x ∈ offsets N) : Cover N ((p,x) :: S) rem := by
  intro T hT ho hv
  have e : (T ++ [(p,x)]) ++ S = T ++ (p,x) :: S := by simp
  have h2 := h (T ++ [(p,x)])
    (by rw [List.map_append]; exact (List.perm_append_singleton _ _).trans (hT.cons p))
    (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ho a ha
      · rw [List.mem_singleton.mp ha]; exact hx)
    (by rw [e]; exact hv)
  rw [e] at h2
  exact h2

theorem cover_done {N : ℕ} : ∀ (rem : List ℕ) (S : List (ℕ × ℤ)), PV N S → Cover N S rem →
    Done N rem S
  | [], S, hv, h => by
    obtain ⟨pv, hp, hd⟩ := h [] (List.Perm.refl _) (fun a ha => by cases ha) hv
    exact fun a => Or.inl (stateMask_dead hp hd a)
  | p :: rem, S, hv, h => fun _ => Or.inr (expand_sound
      (fun x hx hval => cover_done rem ((p,x) :: S) (PV_cons hv hval) (cover_cons h hx)) _)

theorem cover_seed {N p : ℕ} {rem : List ℕ} {i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : Cover N (seedSt N i) (p :: rem)) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0
  · simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hx, if_false]
    have hpv : PV N (seedSt N i) := by
      unfold PV seedSt
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨by simpa using hx, by simp only; omega⟩
    rw [hr, expand_sound (fun x hx hv => ?_)]
    · rfl
    · exact cover_done rem _ (PV_cons hpv hv) (cover_cons h hx)

/-! ### The free-order checker (shifted natural offsets, as in Fast) -/

/-- Take the prime with index m out of the list of unplaced primes. -/
def gpick : ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, [] => none
  | 0, q :: r => some (q, r)
  | m+1, a :: r =>
    match gpick m r with
    | none => none
    | some (q, rest) => some (q, a :: rest)

theorem gpick_perm : ∀ (m : ℕ) (U : List ℕ) (q : ℕ) (rest : List ℕ),
    gpick m U = some (q, rest) → U.Perm (q :: rest)
  | m, [], _, _, h => by cases m <;> simp [gpick] at h
  | 0, a :: r, q, rest, h => by
    rw [gpick] at h
    cases h
    exact List.Perm.refl _
  | m+1, a :: r, q, rest, h => by
    rw [gpick] at h
    cases hg : gpick m r with
    | none => rw [hg] at h; cases h
    | some w =>
      obtain ⟨q', rest'⟩ := w
      rw [hg] at h
      cases h
      exact ((gpick_perm m r q rest' hg).cons a).trans (List.Perm.swap _ _ _)

/-- One node: digit k+1 = dead by pivot st[k]; digit 0 then digit m = place the prime with index m. -/
def gnode (N : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0, U, st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | fuel+1, U, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) =>
        Fast.fkids N q (gnode N fuel rest) st (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 256)
    else bif Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

def gRange (N fuel : ℕ) (U : List ℕ) (m i lo hi c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) =>
    (Fast.fkids N q (gnode N fuel rest) [(3,i),(2,Nat.sub N 1)] (Nat.sub hi lo) lo c).isSome

def gDead (N : ℕ) (U : List ℕ) (i k : ℕ) : Bool :=
  Fast.fdeadIdx N [(3,i),(2,Nat.sub N 1)] U k

theorem fkids_cov {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P (s.map (Fast.decS N))) (st : List (ℕ × ℕ)) :
    ∀ (n j c c' : ℕ), Fast.fkids N p f st n j c = some c' → ∀ j', j ≤ j' → j' < j + n →
      Fast.fvalid N j' st = true → P ((p, Fast.dec N j') :: st.map (Fast.decS N))
  | 0, j, c, c', _, j', h1, h2, _ => by omega
  | n+1, j, c, c', h, j', h1, h2, hv => by
    rw [Fast.fkids] at h
    by_cases hj : Fast.fvalid N j st = true
    · rw [hj, cond_true] at h
      cases hfy : f ((p,j) :: st) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        by_cases e : j' = j
        · subst e; exact hf _ _ _ hfy
        · exact fkids_cov hf st n (j+1) c2 c' h j' (by omega) (by omega) hv
    · have hj2 : Fast.fvalid N j st = false := by simpa using hj
      rw [hj2, cond_false] at h
      by_cases e : j' = j
      · subst e; exact absurd hv hj
      · exact fkids_cov hf st n (j+1) c c' h j' (by omega) (by omega) hv

theorem gdead_cover {N : ℕ} {st : List (ℕ × ℕ)} {U : List ℕ} {k : ℕ}
    (h : Fast.fdeadIdx N st U k = true) : Cover N (st.map (Fast.decS N)) U := by
  rw [Fast.fdeadIdx_eq] at h
  unfold deadIdx at h
  split at h
  · rename_i pv hk
    exact cover_leaf (List.mem_of_getElem? hk) h
  · cases h

theorem mem_offsets {N : ℕ} {x : ℤ} (hx : x ∈ offsets N) : ∃ j, j < 2*N-1 ∧ x = Fast.dec N j := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact ⟨j, List.mem_range.mp hj, rfl⟩

theorem gnode_sound (N : ℕ) : ∀ (fuel : ℕ) (U : List ℕ) (st : List (ℕ × ℕ)) (c c' : ℕ),
    gnode N fuel U st c = some c' → Cover N (st.map (Fast.decS N)) U
  | 0, U, st, c, c', h => by
    rw [gnode] at h
    by_cases hb : (!(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1)) = true
    · exact gdead_cover ((Bool.and_eq_true _ _).mp hb).2
    · have hb2 := eq_false_of_ne_true hb
      rw [hb2, cond_false] at h
      cases h
  | fuel+1, U, st, c, c', h => by
    rw [gnode] at h
    by_cases h0 : Nat.beq (Nat.mod c 16) 0 = true
    · rw [h0, cond_true] at h
      cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => rw [hg] at h; cases h
      | some w =>
        obtain ⟨q, rest⟩ := w
        rw [hg] at h
        refine cover_branch (gpick_perm _ _ _ _ hg) (fun x hx hv => ?_)
        obtain ⟨j, hj, rfl⟩ := mem_offsets hx
        exact fkids_cov (P := fun S => Cover N S rest)
          (fun s c c' hs => gnode_sound N fuel rest s c c' hs) st _ 0 _ _ h j (Nat.zero_le _)
          (by rw [Nat.zero_add]; exact hj) ((Fast.fvalid_eq N j st).trans hv)
    · have h02 := eq_false_of_ne_true h0
      rw [h02, cond_false] at h
      by_cases hd : Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) = true
      · exact gdead_cover hd
      · have hd2 := eq_false_of_ne_true hd
        rw [hd2, cond_false] at h
        cases h

theorem seed_map (N i : ℕ) :
    ([(3,i),(2,Nat.sub N 1)] : List (ℕ × ℕ)).map (Fast.decS N) = seedSt N i := by
  simp [Fast.decS, Fast.dec, seedSt]

/-- First-level offsets lo ≤ j < hi of the prime with index m are all covered. -/
def GCov (N : ℕ) (U : List ℕ) (m i lo hi : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, lo ≤ j → j < hi →
    valid N (seedSt N i) (Fast.dec N j) = true → Cover N ((q, Fast.dec N j) :: seedSt N i) rest

theorem GCov.of {N fuel : ℕ} {U : List ℕ} {m i lo hi c : ℕ}
    (h : gRange N fuel U m i lo hi c = true) : GCov N U m i lo hi := by
  unfold gRange at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp h
    refine ⟨q, rest, hg, fun j h1 h2 hv => ?_⟩
    have h3 := fkids_cov (P := fun S => Cover N S rest)
      (fun s c c' hs => gnode_sound N fuel rest s c c' hs) _ _ lo c c' hc j h1
      (by show j < lo + (hi - lo); omega)
      (by rw [Fast.fvalid_eq, seed_map]; exact hv)
    rw [seed_map] at h3
    exact h3

theorem GCov.app {N : ℕ} {U : List ℕ} {m i a b c : ℕ}
    (h1 : GCov N U m i a b) (h2 : GCov N U m i b c) : GCov N U m i a c := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hl hh hv => ?_⟩
  by_cases hj : j < b
  · exact c1 j hl hj hv
  · exact c2 j (Nat.le_of_not_lt hj) hh hv

theorem GCov.seed {N p : ℕ} {rem : List ℕ} {m i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : GCov N (p :: rem) m i 0 (2*N-1)) : checkOwnerSeed N i = true := by
  obtain ⟨q, rest, e, hc⟩ := h
  refine cover_seed hr hi (cover_branch (gpick_perm _ _ _ _ e) (fun x hx hv => ?_))
  obtain ⟨j, hj, rfl⟩ := mem_offsets hx
  exact hc j (Nat.zero_le _) hj hv

theorem gDead.seed {N p : ℕ} {rem : List ℕ} {i k : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : gDead N (p :: rem) i k = true) : checkOwnerSeed N i = true := by
  have h2 := gdead_cover h
  rw [seed_map] at h2
  exact cover_seed hr hi h2

end Free

namespace Cheap
open Cert Fast Free

/-! ### Class kills: one check at the parent kills a whole set of children

At a state st with the prime C still to place, a pivot pv of st and a set zs of offsets for C:
for every cofactor u allowed at st (cap of st, unplaced rest), either the tests of st already fail,
or for every z in zs the tests of the child (C,z) :: st fail. When C does not divide x_pv - z, the
known part of the child equals that of st and its cofactors are a subset, so the child is dead at pv. -/

def fbit (m j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m j) 1) 1

def fbits (n j m : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih i => pickB (fbit m i) (i :: ih (Nat.succ i)) (ih (Nat.succ i))) n j

def ftest (N p jp : ℕ) (a : ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  fprepD N p a.1 (Nat.blt jp a.2) (fdist jp a.2)

def fclass (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (pv : ℕ × ℕ) (C : ℕ) (zs : List ℕ) : Bool :=
  bif fguard N st rest && inP pv.1 && Nat.blt pv.2 80 && inP C && !(Nat.beq C pv.1) &&
      zs.all (fun z => Nat.blt z 80 && Nat.beq (vq C (fdist pv.2 z)) 0) then
    (fun others =>
      fall (fun c => fcr c [] (others.filterMap (ftest N pv.1 pv.2)) ||
          zs.all (fun z => fcr c [] (((C,z) :: others).filterMap (ftest N pv.1 pv.2))))
        (rest.map fun q => (q,lg q (fcap N st pv.2))) (fkn pv.2 others))
      (st.filter fun a => !(Nat.beq a.1 pv.1))
  else false

/-- Either list the full bitmap, or recover it from the unused interval
by omitting zero, one, or two further offsets. This only selects candidates
for `fclass`, so soundness does not depend on the encoder. -/
def maskBase (c : ℕ) : ℕ :=
  match Nat.mod (Nat.div c 16) 4 with
  | 0 => 1
  | 1 => 128
  | 2 => 16384
  | _ => 2361183241434822606848

def placed : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,i) :: st => Nat.add (Nat.shiftLeft 1 (Nat.mod i 80)) (placed st)

def slots (st : List (ℕ × ℕ)) (acc : ℕ) : ℕ :=
  Nat.sub (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.add 36 (flo st 35)))
    (Nat.shiftLeft 1 (Nat.mod (Nat.sub (fhi st 35) 35) 80))) (placed st)) acc

def maskBits (st : List (ℕ × ℕ)) (acc c : ℕ) : ℕ :=
  let x := Nat.mod (Nat.div c 64) (maskBase c)
  match Nat.mod (Nat.div c 16) 4 with
  | 0 => slots st acc
  | 1 => Nat.sub (slots st acc) (Nat.shiftLeft 1 x)
  | 2 => Nat.sub (Nat.sub (slots st acc) (Nat.shiftLeft 1 (Nat.mod x 128)))
      (Nat.shiftLeft 1 (Nat.div x 128))
  | _ => x

/-- Read n class checks: digit k (pivot index), then two length bits and a mask of offsets. Returns the union mask. -/
def hcls (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, acc, c => some (acc, c)
  | n+1, acc, c =>
    match st[Nat.mod c 16]? with
    | none => none
    | some pv =>
      (fun m => bif fclass N st rest pv C (fbits 80 0 m) then
          hcls N st rest C n (Nat.lor acc m) (Nat.div (Nat.div c 64) (maskBase c))
        else none) (Nat.mod (maskBits st acc c) 1208925819614629174706176)

/-- Children of st by prime p, offsets j..j+n-1, skipping offsets in mask. -/
def hkids (N p : Nat) (f : List (Nat × Nat) → Nat → Option Nat) (st : List (Nat × Nat)) (mask n j c : Nat) : Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ r => some r)
    (fun _ ih i r => pickB (fbit mask i) (ih (Nat.succ i) r)
      (pickB (fvalid N i st)
        (Option.rec (motive := fun _ => Option Nat) none
          (fun rr => ih (Nat.succ i) rr) (f ((p,i)::st) r))
        (ih (Nat.succ i) r))) n j c

/-- One node. Digit 0, m: place prime m, every child below. Digit 15, m, n, n classes: place prime m,
class-covered children skipped. Digit k+1: dead by pivot st[k]. -/
theorem fbitsStep (n j m : Nat) :
    fbits (n+1) j m = (bif fbit m j then j :: fbits n (Nat.succ j) m else fbits n (Nat.succ j) m) := by
  change pickB (fbit m j) (j :: fbits n (Nat.succ j) m) (fbits n (Nat.succ j) m) = _
  cases fbit m j <;> rfl

theorem hkidsStep (N p : Nat) (f : List (Nat × Nat) → Nat → Option Nat)
    (st : List (Nat × Nat)) (mask n j c : Nat) :
    hkids N p f st mask (n+1) j c =
      (bif fvalid N j st && !(fbit mask j) then
        match f ((p,j) :: st) c with
        | none => none
        | some c' => hkids N p f st mask n (Nat.succ j) c'
      else hkids N p f st mask n (Nat.succ j) c) := by
  change pickB (fbit mask j) (hkids N p f st mask n (Nat.succ j) c)
    (pickB (fvalid N j st)
      (Option.rec (motive := fun _ => Option Nat) none
        (fun r => hkids N p f st mask n (Nat.succ j) r) (f ((p,j)::st) c))
      (hkids N p f st mask n (Nat.succ j) c)) = _
  cases fbit mask j <;> cases fvalid N j st <;> cases f ((p,j)::st) c <;> rfl

def hnode (N : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0, U, st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | fuel+1, U, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) => hkids N q (hnode N fuel rest) st 0 (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 256)
    else bif Nat.beq (Nat.mod c 16) 15 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) =>
        match hcls N st rest q (Nat.mod (Nat.div c 256) 16) 0 (Nat.div c 4096) with
        | none => none
        | some (acc, c2) => hkids N q (hnode N fuel rest) st acc (Nat.sub (Nat.mul 2 N) 1) 0 c2
    else bif fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

/-- Chunk check: children lo..hi-1 of st by the prime with index m, skipping mask. -/
def hRange (N fuel : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask lo hi c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) => (hkids N q (hnode N fuel rest) st mask (Nat.sub hi lo) lo c).isSome

/-- Chunk check: the classes of a class node (children by prime m covered by the union mask). -/
def hClass (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (n mask c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) =>
    match hcls N st rest q n 0 c with
    | none => false
    | some (acc, _) => Nat.beq acc mask


/-! ### Soundness -/

theorem fbit_eq (m j : ℕ) : fbit m j = m.testBit j := by
  show Nat.beq ((m >>> j) &&& 1) 1 = _
  rw [nbeq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]

theorem mem_fbits {m z : ℕ} : ∀ (n j : ℕ), z ∈ fbits n j m ↔ j ≤ z ∧ z < j + n ∧ fbit m z = true
  | 0, j => by change z ∈ ([] : List ℕ) ↔ _; simp; omega
  | n+1, j => by
    rw [fbitsStep]
    cases hb : fbit m j
    · rw [cond_false, mem_fbits n (Nat.succ j)]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, by omega, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e; rw [hb] at h3; cases h3
        · omega
    · rw [cond_true, List.mem_cons, mem_fbits n (Nat.succ j)]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨le_refl _, by omega, hb⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · exact Or.inl e.symm
        · exact Or.inr ⟨by omega, by omega, h3⟩

theorem lgo_mono (q : ℕ) : ∀ (f n n' : ℕ), n ≤ n' → lgo q f n ≤ lgo q f n'
  | 0, _, _, _ => le_refl _
  | f+1, n, n', h => by
    simp only [lgo, nble, Bool.cond_decide]
    by_cases h1 : q ≤ n
    · have h2 : q ≤ n' := le_trans h1 h
      rw [if_pos h1, if_pos h2]
      exact Nat.succ_le_succ (lgo_mono q f _ _ (Nat.div_le_div_right h))
    · rw [if_neg h1]; exact Nat.zero_le _

theorem fcap_cons (N : ℕ) (a : ℕ × ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) :
    fcap N (a :: st) jp ≤ fcap N st jp := by
  rw [← fcap_eq, ← fcap_eq, List.map_cons]
  exact gap_cons N _ _ _

theorem fcr_cons_tup {c : ℕ} {t0 : PreparedTest} {L : List PreparedTest}
    (h : fcr c [] (L.map tup) = true) : fcr c [] (tup t0 :: L.map tup) = true := by
  rw [fcr_eq] at h
  rw [← List.map_cons, fcr_eq]
  exact cr_none_cons h

theorem fclass_dead {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {pv : ℕ × ℕ} {C : ℕ} {zs : List ℕ}
    (h : fclass N st rest pv C zs = true) {z : ℕ} (hz : z ∈ zs) :
    fdeadAt N ((C,z) :: st) rest pv = true := by
  unfold fclass at h
  cases hg : (fguard N st rest && inP pv.1 && Nat.blt pv.2 80 && inP C && !(Nat.beq C pv.1) &&
      zs.all (fun z => Nat.blt z 80 && Nat.beq (vq C (fdist pv.2 z)) 0))
  · rw [hg, cond_false] at h; cases h
  rw [hg, cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨hgu, hp1⟩, hp2⟩, hC⟩, hCp⟩, hzs⟩ := hg
  have hz2 := hzs z hz
  simp only [nblt, nbeq, decide_eq_true_eq] at hz2 hp2
  have hgu' := hgu
  simp only [fguard, Bool.and_eq_true, List.all_eq_true, nble, nblt, decide_eq_true_eq] at hgu'
  obtain ⟨⟨hN, hst⟩, hun⟩ := hgu'
  have hfil : ((C,z) :: st).filter (fun a => !(Nat.beq a.1 pv.1)) =
      (C,z) :: st.filter (fun a => !(Nat.beq a.1 pv.1)) := List.filter_cons_of_pos (by simpa using hCp)
  unfold fdeadAt
  have hg2 : (fguard N ((C,z) :: st) rest && inP pv.1 && Nat.blt pv.2 80) = true := by
    simp only [fguard, Bool.and_eq_true, List.all_cons, List.all_eq_true, nble, nblt, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hN, ⟨hC, hz2.1⟩, hst⟩, hun⟩, hp1⟩, hp2⟩
  rw [hg2, cond_true]
  simp only []
  rw [hfil]
  have hkn : fkn pv.2 ((C,z) :: st.filter (fun a => !(Nat.beq a.1 pv.1))) =
      fkn pv.2 (st.filter (fun a => !(Nat.beq a.1 pv.1))) := by
    rw [fkn, hz2.2]; exact Nat.one_mul _
  rw [hkn, fall_eq]
  beta_reduce at h
  rw [fall_eq] at h
  rw [List.all_eq_true] at h ⊢
  intro d hd
  have hd2 : d ∈ A325480Modular.divisorChoices
      (rest.map fun q => (q, lg q (fcap N st pv.2))) :=
    dc_mono (fun q => lg q (fcap N st pv.2)) (fun q => lg q (fcap N ((C,z) :: st) pv.2))
      (fun q => lgo_mono q 7 _ _ (fcap_cons N _ _ _)) rest d hd
  have h1 := h d hd2
  simp only [Bool.or_eq_true, List.all_eq_true] at h1
  rcases h1 with h1 | h1
  · -- the tests of st already fail
    have ho : ∀ a : ℕ × ℕ, a ∈ st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1)) → a.1.Prime ∧ fdist pv.2 a.2 < 128 := by
      intro a ha
      have h := hst a (List.mem_filter.mp ha).1
      refine ⟨inP_prime h.1, ?_⟩
      have hf : fdist pv.2 a.2 = (pv.2 - a.2) + (a.2 - pv.2) := rfl
      omega
    have e1 := ftests_eq (N := N) pv.1 pv.2 (by omega) _ ho
    have e1' : (st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).filterMap (ftest N pv.1 pv.2) =
        (((st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).map (decS N)).filterMap
          (fun (q,y) => prepareTest N pv.1 q (dec N pv.2 - y))).map tup := e1
    rw [e1'] at h1
    show fcr _ [] (((C,z) :: st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).filterMap (ftest N pv.1 pv.2)) = true
    rw [List.filterMap_cons, e1']
    have eC : ftest N pv.1 pv.2 (C,z) = (prepareTest N pv.1 C
        (bif Nat.blt pv.2 z then -((fdist pv.2 z : ℕ) : ℤ) else ((fdist pv.2 z : ℕ) : ℤ))).map tup := by
      have hf : fdist pv.2 z = (pv.2 - z) + (z - pv.2) := rfl
      have hd : fdist pv.2 z < 128 := by omega
      exact fprepD_eq pv.1 _ (inP_prime hC) hd (by omega)
    rw [eC]
    cases prepareTest N pv.1 C _ with
    | none => exact h1
    | some t0 => exact fcr_cons_tup h1
  · exact h1 z hz

theorem fclass_cover {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {pv : ℕ × ℕ} {C : ℕ} {zs : List ℕ}
    (h : fclass N st rest pv C zs = true) (hp : pv ∈ st) {z : ℕ} (hz : z ∈ zs) :
    Cover N (((C,z) :: st).map (decS N)) rest := by
  have h2 := fclass_dead h hz
  rw [fdeadAt_eq] at h2
  exact cover_leaf (List.mem_map_of_mem (List.mem_cons_of_mem _ hp)) h2

/-- Offset j of C is covered by some class check. -/
def ClassOK (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C j : ℕ) : Prop :=
  ∃ pv ∈ st, ∃ zs, fclass N st rest pv C zs = true ∧ j ∈ zs

theorem ClassOK.cover {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {C j : ℕ}
    (h : ClassOK N st rest C j) : Cover N (((C,j) :: st).map (decS N)) rest := by
  obtain ⟨pv, hp, zs, h1, h2⟩ := h
  exact fclass_cover h1 hp h2

theorem fbit_lor (a b j : ℕ) : fbit (Nat.lor a b) j = (fbit a j || fbit b j) := by
  rw [fbit_eq, fbit_eq, fbit_eq]
  exact Nat.testBit_lor a b j

theorem fbit_zero (j : ℕ) : fbit 0 j = false := by
  rw [fbit_eq]; exact Nat.zero_testBit j

theorem hcls_sound (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) :
    ∀ (n acc c acc' c' : ℕ), hcls N st rest C n acc c = some (acc', c') →
      ∀ j, fbit acc' j = true → fbit acc j = true ∨ ClassOK N st rest C j
  | 0, acc, c, acc', c', h, j, hj => by
    rw [hcls] at h; cases h; exact Or.inl hj
  | n+1, acc, c, acc', c', h, j, hj => by
    rw [hcls] at h
    cases hk : st[Nat.mod c 16]? with
    | none => rw [hk] at h; cases h
    | some pv =>
      rw [hk] at h
      simp only [] at h
      cases hf : fclass N st rest pv C (fbits 80 0 (Nat.mod (maskBits st acc c) 1208925819614629174706176)) with
      | false => rw [hf, cond_false] at h; cases h
      | true =>
        rw [hf, cond_true] at h
        rcases hcls_sound N st rest C n _ _ acc' c' h j hj with h2 | h2
        · rw [fbit_lor] at h2
          rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
          · exact Or.inl h3
          · refine Or.inr ⟨pv, List.mem_of_getElem? hk, _, hf, ?_⟩
            rw [mem_fbits]
            have hm := h3
            rw [fbit_eq] at hm
            have hj80 : j < 80 := by
              by_contra hc
              have hx : Nat.mod (maskBits st acc c) 1208925819614629174706176 < 2^j :=
                lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
                  (le_trans (by norm_num : (1208925819614629174706176:ℕ) ≤ 2^80)
                    (Nat.pow_le_pow_right (by norm_num) (by omega)))
              rw [Nat.testBit_eq_false_of_lt hx] at hm
              cases hm
            exact ⟨Nat.zero_le _, by omega, h3⟩
        · exact Or.inr h2

theorem hkids_cov {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P (s.map (decS N))) (st : List (ℕ × ℕ)) (mask : ℕ) :
    ∀ (n j c c' : ℕ), hkids N p f st mask n j c = some c' → ∀ j', j ≤ j' → j' < j + n →
      fvalid N j' st = true → fbit mask j' = false → P (((p, j') :: st).map (decS N))
  | 0, j, c, c', _, j', h1, h2, _, _ => by omega
  | n+1, j, c, c', h, j', h1, h2, hv, hm => by
    rw [hkidsStep] at h
    by_cases hj : (fvalid N j st && !(fbit mask j)) = true
    · rw [hj, cond_true] at h
      cases hfy : f ((p,j) :: st) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        by_cases e : j' = j
        · subst e; exact hf _ _ _ hfy
        · exact hkids_cov hf st mask n (j+1) c2 c' h j' (by omega) (by omega) hv hm
    · have hj2 : (fvalid N j st && !(fbit mask j)) = false := by simpa using hj
      rw [hj2, cond_false] at h
      by_cases e : j' = j
      · subst e; rw [hv, hm] at hj; exact absurd rfl hj
      · exact hkids_cov hf st mask n (j+1) c c' h j' (by omega) (by omega) hv hm

theorem branch_cover {N : ℕ} {st : List (ℕ × ℕ)} {U : List ℕ} {q : ℕ} {rest : List ℕ}
    (hU : U.Perm (q :: rest))
    (h : ∀ j, j < 2*N-1 → fvalid N j st = true → Cover N (((q,j) :: st).map (decS N)) rest) :
    Cover N (st.map (decS N)) U := by
  refine cover_branch hU (fun x hx hv => ?_)
  obtain ⟨j, hj, rfl⟩ := mem_offsets hx
  exact h j hj ((fvalid_eq N j st).trans hv)

theorem hnode_sound (N : ℕ) : ∀ (fuel : ℕ) (U : List ℕ) (st : List (ℕ × ℕ)) (c c' : ℕ),
    hnode N fuel U st c = some c' → Cover N (st.map (decS N)) U
  | 0, U, st, c, c', h => by
    rw [hnode] at h
    by_cases hb : (!(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1)) = true
    · exact gdead_cover ((Bool.and_eq_true _ _).mp hb).2
    · have hb2 := eq_false_of_ne_true hb
      rw [hb2, cond_false] at h
      cases h
  | fuel+1, U, st, c, c', h => by
    rw [hnode] at h
    by_cases h0 : Nat.beq (Nat.mod c 16) 0 = true
    · rw [h0, cond_true] at h
      cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => rw [hg] at h; cases h
      | some w =>
        obtain ⟨q, rest⟩ := w
        rw [hg] at h
        refine branch_cover (gpick_perm _ _ _ _ hg) (fun j hj hv => ?_)
        exact hkids_cov (P := fun S => Cover N S rest)
          (fun s c c' hs => hnode_sound N fuel rest s c c' hs) st 0 _ 0 _ _ h j (Nat.zero_le _)
          (by rw [Nat.zero_add]; exact hj) hv (fbit_zero j)
    · have h02 := eq_false_of_ne_true h0
      rw [h02, cond_false] at h
      by_cases h15 : Nat.beq (Nat.mod c 16) 15 = true
      · rw [h15, cond_true] at h
        cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
        | none => rw [hg] at h; cases h
        | some w =>
          obtain ⟨q, rest⟩ := w
          rw [hg] at h
          simp only [] at h
          cases hc : hcls N st rest q (Nat.mod (Nat.div c 256) 16) 0 (Nat.div c 4096) with
          | none => rw [hc] at h; cases h
          | some w2 =>
            obtain ⟨acc, c2⟩ := w2
            rw [hc] at h
            refine branch_cover (gpick_perm _ _ _ _ hg) (fun j hj hv => ?_)
            cases hm : fbit acc j with
            | true =>
              rcases hcls_sound N st rest q _ 0 _ acc c2 hc j hm with h1 | h1
              · rw [fbit_zero] at h1; cases h1
              · exact h1.cover
            | false =>
              exact hkids_cov (P := fun S => Cover N S rest)
                (fun s c c' hs => hnode_sound N fuel rest s c c' hs) st acc _ 0 _ _ h j (Nat.zero_le _)
                (by rw [Nat.zero_add]; exact hj) hv hm
      · have h152 := eq_false_of_ne_true h15
        rw [h152, cond_false] at h
        by_cases hd : fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) = true
        · exact gdead_cover hd
        · have hd2 := eq_false_of_ne_true hd
          rw [hd2, cond_false] at h
          cases h

/-! ### Assembly of chunk checks -/

/-- Children lo..hi-1 by the prime with index m, outside mask, are covered. -/
def HC (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask lo hi : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, lo ≤ j → j < hi → fvalid N j st = true →
    fbit mask j = false → Cover N (((q,j) :: st).map (decS N)) rest

/-- Children in mask by the prime with index m are covered. -/
def CC (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, fbit mask j = true → fvalid N j st = true →
    Cover N (((q,j) :: st).map (decS N)) rest

theorem HC.of {N fuel : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask lo hi c : ℕ}
    (h : hRange N fuel U m st mask lo hi c = true) : HC N U m st mask lo hi := by
  unfold hRange at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨q, rest, hg, fun j h1 h2 hv hm => hkids_cov (P := fun S => Cover N S rest)
      (fun s c c' hs => hnode_sound N fuel rest s c c' hs) _ _ _ lo c c' hc j h1
      (by show j < lo + (hi - lo); omega) hv hm⟩

theorem HC.app {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask a b c : ℕ}
    (h1 : HC N U m st mask a b) (h2 : HC N U m st mask b c) : HC N U m st mask a c := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hl hh hv hm => ?_⟩
  by_cases hj : j < b
  · exact c1 j hl hj hv hm
  · exact c2 j (Nat.le_of_not_lt hj) hh hv hm

theorem HC.one {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask j q : ℕ} {rest : List ℕ}
    (hg : gpick m U = some (q, rest)) (h : Cover N (((q,j) :: st).map (decS N)) rest) :
    HC N U m st mask j (j+1) :=
  ⟨q, rest, hg, fun j' h1 h2 _ _ => by
    have : j' = j := by omega
    subst this; exact h⟩

theorem CC.of {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {n mask c : ℕ}
    (h : hClass N U m st n mask c = true) : CC N U m st mask := by
  unfold hClass at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    simp only [] at h
    cases hc : hcls N st rest q n 0 c with
    | none => rw [hc] at h; cases h
    | some w2 =>
      obtain ⟨acc, c2⟩ := w2
      rw [hc] at h
      simp only [nbeq, decide_eq_true_eq] at h
      subst h
      refine ⟨q, rest, hg, fun j hj _ => ?_⟩
      rcases hcls_sound N st rest q n 0 c acc c2 hc j hj with h1 | h1
      · rw [fbit_zero] at h1; cases h1
      · exact h1.cover

theorem CC.union {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {a b : ℕ}
    (h1 : CC N U m st a) (h2 : CC N U m st b) : CC N U m st (Nat.lor a b) := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hj hv => ?_⟩
  rw [fbit_lor] at hj
  rcases Bool.or_eq_true_iff.mp hj with h | h
  · exact c1 j h hv
  · exact c2 j h hv

theorem CC.cast {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {a b : ℕ}
    (h : CC N U m st a) (e : a = b) : CC N U m st b := e ▸ h

theorem CC.zero {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {q : ℕ} {rest : List ℕ}
    (hg : gpick m U = some (q, rest)) : CC N U m st 0 :=
  ⟨q, rest, hg, fun j hj _ => by rw [fbit_zero] at hj; cases hj⟩

theorem node_cover {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask : ℕ}
    (h1 : HC N U m st mask 0 (2*N-1)) (h2 : CC N U m st mask) : Cover N (st.map (decS N)) U := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine branch_cover (gpick_perm _ _ _ _ e1) (fun j hj hv => ?_)
  cases hm : fbit mask j with
  | true => exact c2 j hm hv
  | false => exact c1 j (Nat.zero_le _) hj hv hm

end Cheap

theorem r36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide


theorem seed35 : checkOwnerSeed 36 35 = true := by decide

set_option maxHeartbeats 0 in
abbrev top0 : Free.Cover 36 (Cert.seedSt 36 0) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,0),(2,35)] 0 0 16 0x4d1222be20000000009020800131000000000b4ebafff5813f9934853c114f31333680a78000000001ffbeb6fec447ccd2423e681114f34088a7802de664d214f000000000b7e7faff5888f99f485bc216f12690a7891f404fc49a429e47d114f33e90b799f4453ccfa229e67d114f000000000a7f7f4371888f8974843c4f2229e10af9094047c8fa42de479114f24280a78000000001df9eb7fec447cc016f20a809f922404fc8fa029e625d210f000000000bf77bc7dd888f89d4857c46a023e62271013f000000000bf77debfd888f89b4453c84a029e40d014f1330808f89b4453c000000002f7ddfb5f6223e669114f33e90b791a4453cc912029e20087984000000000ddbb76cdb022f33488a799a4453c000000002f3dfa38e6223e180000000041a9a9f20c497c215f212808f8029e271013f23a80a78000000005dfb7f3bec447cc013f124280a7991a4053d05111884fc000000002ffdf9bab6223e245213f12690a79034053c013f138809f8000000001ff9ff7eec447c30000000003ef7bf7ad911f8974843c014f23a90af8934853c8ea027e261011f12e908780000000057fbec3f6c447c49a429e10b799f485bc452027e415013f20280a7901404fc8fa027e25d210f12e90878934853c4ba421e0000000014deaede8b111f52e908789d4857c215f0043c84a023e00a791e4053c4ba421e00000000167cdfdf73111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,0),(2,35)] 0 16 32 0x100000000055ff7f6fac09bc215f212808f8029e271013f23a80a780000000055fb7f3fec447c200000000096ecb7659890f98974843c490a029e625d210f414446213f000000000b7f3e6fb9888f842be10af9034053c822027e10af8000000001df9ff7fec447cc4a229e625114f20680a791d4857c49a429e475013f004fc84a229e0000000015befb0ffb111f11088a7842dea7d216f20a809f9014053c80a027e405011f21088a78974843c442229e25d210f000000000a6f576f4d888f9974843c43a229e10af8021e425011f0053c8f2029e21d114f000000000b366fefbd888f89824443c44490202be631112f11111088a78000000000c0100000c800000000392e6c86f604fe615114f0843c81a029e415114f20a88a78027e0000000017f8ff5dfb111f320680a79984047cc22229e10878000000005ff3ff7bac447cc80a027e489014f120688a79974047c114f32690a78000000005ffbb53f2c447c48a427e675215f20488a78029e409114f320488a79934853c000000000ffcbbb3f6223e405114f3120288a78000000005ffaef7fec447cc43a027e10a78429e10a78000000005fe37f7fec447ccfa42de111000000000e91d23a45810f99f485bcd12427e67d216f344909f80000000044b89614ac4000000001d23a47486043e685114f1124080af8800000000000000080c80000000000000080062000000001ff3f92dfb037f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,0),(2,35)] 0 32 71 0x275215f11a808f9889c404fc000000000fddf7bff6223e425014f20680a7889c404fc49a429e0000000017beefdefb111f12e908791f485bc4ba421e6489014f10043cc20000000004eddbb76d81178974843c4ea42be00000000139efd1e73111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,0),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,0),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed0 : checkOwnerSeed 36 0 = true :=
  Free.cover_seed r36 (by decide) top0

set_option maxHeartbeats 0 in
abbrev top1 : Free.Cover 36 (Cert.seedSt 36 1) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,1),(2,35)] 0 0 16 0x4470c880000000002020000062000000001ed6fcbf77037f34288a79a14453ccda423e685114f20080a79a14453ccf2029e659011f124909f9944853c000000009f6bbd2ee6223e681114f34088a791e4857c8da023e00b78000000013ff7b8ffdc447cc492427e108791f4453c4902027e67d010f12890a78000000013f67b6eedc447c4a2429e261210f0453c90242de00878984843c8f2229e46d011f13090878000000003bc7da7fdc447c4ea229e411014f312808f9024053c48ea229e279215f23a88a78000000013ff1eeabdc447cc4c2421e229013f3008087892484fcc492427e671114f12890a78000000013775fed59c447c4a2429e646d011f23e80a799b4453c000000009ffbfd76ee223e251214f0053c832027e415013f10043c4a2429e000000004fecefadf7111f1309087892484fcc4a2429e249213f0000000027feffdf63888f892484fc4a2429e251214f0857c4a2429e225013f0053c822029e475013f124909f892484fc0000000084d3ff74ee223e226c74423e261210f20c809f91e404fc8ea027e475014f124909f892484fc000000009efbfe4b6e223e18000000002ffdffed5c89bc492427e18000000016767bff74c89bc8fa029e269013f0000000023feffdbeb888f89e4857c492427e22d013f20e80a7906404fc010f124909f8000000011eb7fefb9c447c4c2421e0087920485bc8ea027e000000000ffdfdbff3111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,1),(2,35)] 0 16 31 0x492427e251214f12890a78944853c44a027e00879044053c8ea027e10af892484fc0000000084d3ff75ee223e10000000013d99eccf4c487c832027e479013f004fc014f124909f892484fc000000009efbfe4bee223e10000000013e9ff4ff8c487c44a229e08000000006407acca0c083c8fa029e08a78000000011ef7fedfdc447c4f242be249213f21088a79074053c832027e00879884453c000000008f1bff7dee223e61d114f085bc472423e41d114f0043c83a229e41d114f12280b79074453c8da023e481014f20e88a791c4053c4f242be681216f30e88a79874453c000000009782ac6aa6223e261210f20880a7920485bc8ea027e000000004ff5fdbff7111f0843c210f0843c82a229e6415114f30047c492427e000000004dd1ff1fd7111f20888a7899e404fc8fa029e251214f0000000027fef79fbb888f9834453cc1a229e681216f3124909f9034453cccca027e0000000007fcf3bbf7111f0400000000bfd6faff4e043e665012f130888a78000000000000a0010c400000000bffeab5b6e04fe08a78429e660d014f0453c4214f0453c000000009bf94b7fee223e6249213f3008087802de479013f23a809f8984843cca2429e249213f0000000027beaf9f8b888f988404fcca2000000001d23a47487021f324888a7892484fccd22229e000000004ffcf7bfe7111f13090878229e08a7998229e000000004fb5fbb7f7111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,1),(2,35)] 0 31 71 0x6251214f20e80a78984843c010f08f0f809bc014f10043c492427e261210f0000000007e0d79fb9888f8984843c452027e419013f124909f9892484fc492427e251214f0000000026eebfdeb3888f8944853cc8da023e47d014f12890a78000000011ff7fafddc447c4a2429e41d014f20c809f842de200878944853c0000000097d9df5fee223e1800000001313fd7ff4c49bc492427e249213f43c90af8984843c014f004fc4c2421e0000000041bdfabff7111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,1),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,1),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed1 : checkOwnerSeed 36 1 = true :=
  Free.cover_seed r36 (by decide) top1

set_option maxHeartbeats 0 in
abbrev top2 : Free.Cover 36 (Cert.seedSt 36 2) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,2),(2,35)] 0 0 16 0x316809f989a24453c00000001bf77daffde223e685114f0857c90a229e605011f20e80a7907404fc90a229e00b79204053c90a42de000000009cc97e77ef111f24088a7907404fc4aa429e255214f000000006ff9ffbdd7888f9054053cc02021e47d114f23e88a799f4453c4ca421e255214f000000006ffcbb9af7888f842de279114f13c88a7802de479114f005bc8f2229e265210f13290878000000034fefec6e3c447c4ea229e475114f0843c8ea229e475114f000000002ff1ffb7f7888f99c4453c215f23888a791c4453c8e2229e481014f33888a780000000367cdfdd7bc447cd0a42de605010f20280a789e404fc4da229e26d114f000000006f7ddfbdf1888f89f4857c4aa429e6485216f13290879154853c00000000bf77fcdbde223e19c1f110f89a405bc48e2023e491010f12a90a7aa1485bc4aa429e24d213f000000006ffdda9f15888f893484fc4ca421e411014f23c809f8000000027fe7fdfdbc447c4ca421e10af9054053c90a42de2455214f24080a780000000277e7adfebc447c83a027e495013f24a80a78400000000dbefdf7ecb021f12a90a7aa1485bc00000001bff75efd8e223ea85216f13290879891c4047c50e0f8847cc8ca027e265210f54290b780000000179efd1e71c447cc4c8da027e000000001ffbef6feb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,2),(2,35)] 0 16 31 0x93484fcc3a027e411014f004fc000000013df3feffde223e229114f0857c82a029e485216f122a90a79204053c000000013af3d6ffde223e425114f20280a79254053c84a229e625114f31288a78000000037eeebdfb9c447cc42229e24d213f31088a7840000000000c0495007025f13290879084453c210f20a80a79084453d422027e491013f202809f8994843c842229e685216f13290878994843c000000001b029ccdde223e61d114f30e88a79891c4047c50e0f8847ccc3a229e08a79a1485bc00000001bcd7e8f39e223e619114f3130843c000000013fe7dedfde223e615114f126909f8429e455214f320a88a789a404fc000000003ff6eecfde223e611114f30280879254053c912029e411114f005bc4ca421e611114f000000006bfcf61ff5888f9034453c81a229e40d114f000000006ffd7fbdf7888f8229e6265210f0453c114f0453c214f08000000019efef7f59e243e08a79a1485bc00000001bdf67cb94e223e41087987404fc4cf2027e669013f000000002ff9debbf7888f842be265210f0853cd02029e67d014f000000006efdaf9ff7888f9a1485bcd2a229e495114f334a88a78000000036fcfbdfebc447cc80a027e265210f32a90a78000000037fef9dff9c447c216f0453cd0a42de265210f22a90a78229e679013f0453c114f0453ccfa42be00000000d37abb7a67111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,2),(2,35)] 0 31 71 0x1132908789921485bc30000000029dffffdb191378000000017fefcddd8c447c216f126909f893484fc8aa429e0087921485bc49a427e24d213f1329087893484fc0000000127f7f63716223e87d215f0857c4aa429e265210f210808f9204053c4ca421e00000000c9f37f7def111f085bc83a027e405014f13c809f842de10b7842de00000000d6fbbf7be3111f43e90af8954853c452027e40d010f20a80a7a84404fc4ca421e405013f12a90a78994843cd0a42de00000000cb8b2e7eef111f0ce0f8887c4d202de2471011f24880878954853c215f0857c49a427e00000000ddfbb53f2b111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,2),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,2),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed2 : checkOwnerSeed 36 2 = true :=
  Free.cover_seed r36 (by decide) top2

set_option maxHeartbeats 0 in
abbrev top3 : Free.Cover 36 (Cert.seedSt 36 3) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,3),(2,35)] 0 0 7 0x108d4043c316f13288af8862de465115f20a80af8891d4443c44ca22be208b788964053c116f13288af800000000020001000c8000000021837e0443604fe24d015f12098af802de261115f005bc48262be22d015f12098af9064057c4448c222be2495010f12098af8964453c4e2221e2259114f12098af800000000000040400c80000000101ac0d8a8604fe25d115f136888788974457c448ba22be222222241315f122e88af91d4057c016f13688878954453c4a202be00000001000000020320000000001c5724603813f8924057c484aa22be08b79094057c10000000067efdeb767811f89044057c492202be00af9214057c44b098c4bc4ba029e2255115f12688a7800000000040002000c8000000008132e4f90604fe251115f212498a78a984443c45a029e2409010f0400000000bdfbf7ef0e047e2222259012f112498a7800000001000000820c80000000010497d26a604fe241315f005bc8446a025e431012f1134480af91a404bc4ba221e2259014f12688af8924c53c00000000100002802640000000001a6f81e03027f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,3),(2,35)] 0 7 13 0x208878221e22208878802be2675114f12098af888221e00000001c6f2cb138f017f0400000003afbffdb7be04be22489110f10888000000057bf7ef5e3c08fc4300000000eb7ffe6fef892f8888994043ccf222be000000008000240103200000000a97aacc563813f885405bc016f10453ccda229e475115f1248889788891f4057ccda229e685110f33a88af8000000072b01f6ae5c05fc4a2427e271100000000cddff9bbed812789a4843d10242be269210f0d294888fd10242be00879064053c4b2429e409014f24a909f9164853c448fa027e10000000047fa7fd1f6c087c4b2429e26d013f12c90a79a2485bc4b2429e251213f33888a7800000004188c289a0c447c4fa221e2255012f005bc4da22be231310f10c98b78a874053c8fa221e2491015f113688af8a44043c4da22be47d110f53e888788994453ccda22be000000008a51e11917017f134908789a4843c300000000cf9efbf2cd8127842de689216f0857d50242be259214f54490b788a405bc4d2421e425013f0c000000013febff5bbe043e009f925404fc8b2429e269210f22c90a78964853c8fa027e008789a4843c4b2429e259214f44090af89a4843c90242be00000000000384940f111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,3),(2,35)] 0 13 25 0x31a888f90814443c444482a22be475015f30a88af802de200000000144000040b200000000251577b44b813f8904c57c4462621e00b79804443c482222be2411115f20280a788804443c448262be08a79844457c0000000000100000064000000004b254ed8d7027f10457c115f130a88a7802be200000001cfcaf37fdf017f30488af88c4c43cc1222be441315f112098af822be000000001000000003200000000e3beacffe7813f88c4c43d52a229e695114f30288af89a54453c440000000080000001064000000010d7f3dfe5b027f32098af9a64457c4c8262be2222222641315f005bcca202be0000000040000010832000000000d5b88f62b813f88864c5bc4c0a229e605114f0400000002bfdfdbff3e043e000000000100008003200000000a75fe7bf4f813f89a44457c462621e2200af88000000073f3e8eff7c05fccea225e218af8822be685114f100000000e77d3df9ef80bf9a24457c4b222be241315f34488af89224457c444932221e489115f134488af89000000000000000800c8000000029be15915b604fe425016f34288af8904c57c114f33e88a78981444bc44d0a22be222312000000002726e45c8b810f9a14457c40000000001000080064000000008c07dab95b027f1112098af9a04457cd22221e681115f34088af88888621e481115f248888789a04457c800000000000800000640000000084eb3a1d4b027f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,3),(2,35)] 0 25 32 0x239114f12880a78904c57c44812021e421110f121888af8888884443c472229e2239114f005bc4a202be400000000088080001320000000020b281ac61813f89a4843c300000000cf75fff3ad813789a4843c4b2429e180000000363efdfbf7c88bcd1242de241211f13490878021e08000000037a5ff2ff1c087cc0a021e10a79204857c92a427e405013f134908788964853c100000000ef67ff3fe9810f8027e47d014f12c90a78400000001064c993247022f12c90a78964853c300000000e67fafffad91378964853c2000000006a47d63ea1810f894484fc3000000000e67df33ed911f800000002010880880c447c448262be2241112f1111112098af8200000001cf5f2f7edf023f10057c4b2025e2241315f1208897800000004080100081c800000001805578438604fe09511011798b4453c84a22be425115f124880af8888229e241315f31688a7800000000000008200c8000000039d736087be04fe211110f11280878600000000cddbb76edf123f31088af9084457c4444010f208888788844443c30000000027efdfbf6b891f8974043c000000000200000006400000000d88aaf99d3027f0443c4110f20a80af88221e61d115f1113c80b78221e000000004020002083200000000c4e5cecda9813f9085405bc48262be2621114f111130488878600000001d7f6ffdfdb021f30c88af9864457c000000000008800006400000000cf222b5d9f027f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,3),(2,35)] 0 32 37 0x49a02be245014f111880a78914457c872023e222218000000067dfbf7ef4c48fc48262be235110f112288af88d4443c48a22be000000000000340003200000000472b00a2ad813f894484fc300000000c62fbffbad8137a204857c4d2421e1a529111fa204857c010f20c80a78964853c812029e10b79164853c448fa027e10000000043fa7fd3f6c087c4b2429e26d013f0c000000039fcf7fefbe44de10b7842de10b7842de18000000003ffbdc7d6c89bc000000020c46144d06223e18000000031ff7ffb70c89bc4a2427e18000000065fdefffd6c09bc215f44090afa204857d50242bea79016f24490b78904800000001afdfb7fbb6049e495014f13490878964053c4b2029e265016f24490b789a4843cd1242dea81215f0c000000028fffd7fdbe44de269210f54490b789a4843c0000000021c7854036223e099190117822de2425015f2128887822de22219316f10057c114f24280af88021e218000000054deeef777c08bc116f045bc0000000000081000064000000008b8b002d57027f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,3),(2,35)] 0 37 71 0x448262be00b788e4053c86a029e224d115f11110443c44c2023e46d014f10c98b790800000000001020000c800000001112360d28604fe269210f0c0000000233739b9c86043e1000000004557f7fd90c49bc50242be489216f114809f909404fc2000000000ffaffd7e9810f89024053c44a2427e485013f14090af91f404fc4d2023e259214f13490879214043c4a2427e259214f12c90a7a9a4843c4a2427e259214f0c000000008efbffcb8644de000000001c85180003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,3),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,3),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed3 : checkOwnerSeed 36 3 = true :=
  Free.cover_seed r36 (by decide) top3

set_option maxHeartbeats 0 in
abbrev top4 : Free.Cover 36 (Cert.seedSt 36 4) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,4),(2,35)] 0 0 14 0x281114f336908799204453c216f324088a7842de10b7842de000000035debdd7937111f34290af802de10b799f4453c216f00000001aff7fedbdd888f842de10b79074053c8f2229e259016f22e90a78000000057fbf737efc447c4ba429e245211f004fcc4216f24480a7842de675114f00000001af67f8f5cf888f8698ac447e25d214f0857c4da421e00a78421e080000000f7f9fffd2fc093c011f22e90a78600000003976eddb337022f000000018b875efbdf888fa9b4843c216f12e90a78914847cc1a021e41d013f24480a789b4843c216f085bc216f0800000000bb7dfff66e241e255213f00000001a675feb989888f98029e10b7842de10b7980000000d7fbcd7f6fc447c4ba429ea6d210f12e90a78974853c216f085bcc214f24290af8974853c00000004369bfbed7e223e26d210f212809f8842de10b791d404fc4aa427e000000035feff1bf37111f0c000000003eff8fdf26049e10b78021e45d214f24480a7842de26d210f1369087895484fc00000002bbddf8fb2e223e25d214f085bc216f085bc83a029e009f91c4047c216f000000000fa7beffd5888f895484fc4da421e10b7889404fc216f0853c8ba429e00a78889405bc90a029e0000000047652cffb7111f1369087889404fc3000000000f3e7cf9d18117842de000000001faffdff9b111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,4),(2,35)] 0 14 29 0x10000000097cffeff2cc49bc216f005bc8ba429e489014f085bcc4a229e26d210f31288a79894453c00000006bb5df8fb2e223e10878421e25d214f085bc216f20e80a78421e881013f0843c000000003e9efbff76223e61d114f20e88a789b4843c216f085bc214f20e88a7842de2625016f20e88a780000000d1d94b3fefc447c216f13690879064453c832229e10b7895484fc00000006bf4ffbff36223e645d214f085bc216f30a88a780000000d7faff7f2fc447cc114f0853c114f124480a7842de10a78229e66d210f0453c00000006bbdbcada3e223e10b789b4843cc81a229e6000000031feeddffbf111f223369087842de609114f085bc216f34c909f9174853c216f30488a78000000014d3d77defc447c4490e8443cc4a027e681013f0453d10a42be000000035fefbdffb3111f12a909f9974853c216f0400000007bfcfbff97e049e080000000f3fbf77f6fc093c4aa427e000000025befddffaf111f1130288a7800000004000000080c8000000000000088006200000002dfbbcbbdbf037f34888a798400000002dd7bf7ef9f122f30e80a7899e4847c00000004bedfcbff7e223e08a78229e08a7842de208a780000000d3fbea7fefc447c2000000018ddeeef751890f909404fc216f085bc00000006bfd7fbf77e223e10b799a14453c216f24288a7907404fc90a229e10b7842de0000000247ebccffbf111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,4),(2,35)] 0 29 71 0x216f08000000038f9f3e7c06045e26d210f085bc4da421e10b788027e26d210f085bc0000000296cbdbef06223ea6d210f11c809f9907404fc216f312a909f842de10b780000000977af77e48c447c016f085bc4ba429e000000035feffdf7b3111f085bc216f20e80a789b4843c4b202de45d214f085bc000000023fdfb9bf76223e610b79094053c484000000079fcffff97e029e11a0f012791d404fc216f085bc000000069d5ffb5f5e223ea6d210f085bc4ba429e245211f0857c215f24480a789b4843c216f085bc216f0c00000000afffaffb6e44de10af80000000d13aff5dc4c447cc216f085bc216f085bcc00000006b7de6bff7e223e231114f53690878974853c4ba429e10b7842de610a79214857c4ba429e00000002194dfdf7bf111f31688a7909404fc4216f085bc8ea027e255213f00000001af77f8dfdb888f842de629114f31488a789b4843c216f085bc210f0c00000007becffff97e049e26d210f0853c100000001efb7bffed7812789b4843c200000001cbb76edd9b8117901404fc014f0c000000072eddbb766e045e009f91e4053c2000000010a3468d1838117842de0000000116050993bf111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,4),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,4),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed4 : checkOwnerSeed 36 4 = true :=
  Free.cover_seed r36 (by decide) top4

set_option maxHeartbeats 0 in
abbrev top5 : Free.Cover 36 (Cert.seedSt 36 5) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,5),(2,35)] 0 0 15 0x13890879a14453cc22021e10a7927404fcc912029e00000006cfdaf8ff7f111f34088a79204453cce2421e481114f340809f802de271210f34088a79a04453c0000000dbfbbf0f2be223e67d114f33e88a78421e47d114f0053c8c2429e6000000065f9ffabf7b111f12c909f89c4843c4e2421e271210f3138908789c4843cc00000008bb97f7befe223e100000001b2ddd6ea90c087c216f13090a78027e421013f342809f9a4485bcd1242be000000069bd7fbef67111f13890879044043c92242de271014f24480a780000001b7f7ee7ddfc447c4e2421e271210f24490af9924485bccd2242de271210f138908789c4843c4e2421e00000006db5dfbd12f111f13090a789c4843d51242be491216f114809f89184853cc4c2429e271210f000000016eaf3dfe37888f98984853c4e2421e421014f23090a780000001b577feff9fc447c44400000005bfdff7fa46629e291216f44490af842be271210f13890878021e425013f0053c4e2421ea91216f000000010365fdf79f888faa4485bc4b2427e259213f12c909f896484fc44e2421e271210f54890b78000000036f57ef697c447c4c2429e221014f112c909f8000000036f7fedfdbc447c216f12c909f9084053c014f0000000007effdffbb888f89c4843cc4e2421e62000000001bd7f9ff7b111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,5),(2,35)] 0 15 29 0x625114f54890b78421e425114f0843c210f0843c210f0843cc4a229e00000006db95fbda5f111f31088a79984853c014f21088a780000001b6f7fedfdfc447cc3a229e261214f085bcc3a229e421014f0053c000000091f9ff7fefe223e6619114f20c88a79064453cc4e2421e00000006d7d3fbfe7f111f0853c2000000036dfdfefeb1891f8229e10a78429e08a79844043c114f310809f82704c049e08a78000000105b0feefdfc447c2000000014ffaffd781890f9844453cd2242de6411114f24280a79204053cd2242de691216f34890b78229e00000002dbddfa5c3f111f3314809f8029e60d114f34890b780000001b7f7befed7c447ccc2429e691216f21080a7927484fcd1242be661214f33090a780000001b3f79e6fdfc447c4e2421e69d114f314809f927404fc4e2421e685013f13890879984853c00000005bfbd67fcee223e6691216f30880879984853c93a027e09c13012799f4053c4b2427e00000006cfd6dbbf7b111f0453cc0a229e180000001b7d7faffdfc887ccfa225e605114f30288a79814453c000000000002400006200000003d77e4df76f027f34888a79984853ccc2429e421014f0053c922229e661214f34888a780000001b757fcdfc7c447c114f0453cc83a029e100000001b3dcdeeed7c487c4e2421e00000006decbfbbf7f111f34488a79a24453cd12229e10879224453cd12229e000000025f9ff9ff7f111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,5),(2,35)] 0 29 71 0x12098a7a8a404fc014f10c53c4f2027e00000002dfdf6b7f03111f1389087896484fc822021e10a7899224053c000000099fb5f3fe86223e271210f11880b78a74043c8c2429e485014f13890878984853c4e2421e00000006dfddf8f943111f13090a78421e180000001c3d7af5e9cc08bc014f13090a78000000197e7febfdcc447c216f1389087842de10b7989c4843c216f3000000020ee5fdffbd888f89c4843c215f0857c215f0053c0000000d9fbf73fefe223e271210f13890879224857cc92242de6691216f1389087aa4485bc4e2421e271210f138908780000001b4d77ef44bc447c46a229e271210f54490af924485bc452027e2461214f313090a789c4843c00000005b2bcf7fcde223e6261214f21080a79184853c0000000dabbff7fefe223e08000000195bbf3bf58c093c4e2421e249211f138908790b404fc452027e409010f2008087848844043e2491216f342809f89c4843c013f13090a79a24857c4e2421e261214f13890879a4485bc4c2429e691216f12c909f80000001b605589401c447cc52229e689215f34490af842be271210f13890879044043c84a027e00a789c4843cd2242de00000006064bfbef7f111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,5),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,5),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed5 : checkOwnerSeed 36 5 = true :=
  Free.cover_seed r36 (by decide) top5

set_option maxHeartbeats 0 in
abbrev top6 : Free.Cover 36 (Cert.seedSt 36 6) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,6),(2,35)] 0 0 15 0x42be10af8994853cc215f0857c215f0857cd0a229e0000000ddb3fc6ee7f111f0c000000039f7fba1c8644be695216f30a80879054053ccea421e10af9204453cd02229e10000000127be97df0bc48fccca429e0000000dd7bbf1765f111f0857c4ca429e10af840000000983264c9833122f34a90b7842be239016f0857c922029e10af842be00000001cd3f779ef7111f13290a784000000078dfef59edb024f0857c215f004fc842029e421013f0857c942021e0000000d8d97b7deff111f321280a7928484fc215f23290a7998000000377ef35fbbdc447c4ca429e10af840000000f9f3e7cf0f3022f24880a78994853c215f00000006ef5ffbfb37888f9842be425014f0857cc902027e695216f13290a78000000373eff97c3fc447c215f13290a79094c00000017bf7effe9de049e10af840000000f5efbf7dcbf021f242809f842be10af8000000177efdcdf3dc447c4ea421e275210f30857cc00000009bf7eeffcfe223e1000000007737dd7ba0c49bc215f0857c4215f00000000efd7fbf75f888f842de10af8994853c4ba427e10af842be275210f240809f9224043c4ba427e275210f0857c00000002275febb89e223e25d213f0857c8ea421e10af8429e009f842be10af9244053c90a027e000000009d94b3feef111f0857c45a027e2000000004fbff7fef7111f21280a79842be000000001fbff7defb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,6),(2,35)] 0 15 28 0x300000006eeeffdfd4189079994853c215f33a90878429e10af842be10af840000000f9f5ff7eeff024f242809f8000000367652cffbfc447c315f33290a7842be10af90b404fcd42021e10af8000000253ebfdffafc447c114f0453c114f0857ccea421e0000000ddfb7f7deef111f0857c82a229e10af842be491014f0857c4ba427e0000000ddfbbc6fedf111f334a90b79044453c8ca429e10af9044453c822229e411114f13a9087a8880000002f5ff7eff3fc84fcc22229e0000000dd7bd95b47f111f080000000bbfbdffdd8624de100000003e7dfbefdb6c487c215f0857ccea421e0000000d9fbeb7feff111f34a90b79284453cc5a027e625011f3508087842be00000005dfbe76feff111f23a908799d4053cd0c8800000002208000044620000000ecfa7bf3cdf037f080000000bbbffb9dd8624de080000003f7ebf7fd3fc093c016f34880a78994853c215f00000006efdf6bff67888f9a54453ccea421e610af9194853cc215f34a88a79a5485bcd2a229e0000000dd7af67e4df111f24888a79a44453c215f33290a79244453c215f30853c215f00000004669bfbef7f888f842be08a790b404fc114f0453c215f0453c114f00000006ebcdf9df5f888f897484fcc912229e10af89224453c8ca429e00000009ddbf95feff111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,6),(2,35)] 0 28 41 0xc862029e10af89264053c912027e00000009ddbf97fe83111f0857c852029e610af842be10af842be275210f00000006ed9fe3f721888f8600000000cfbfdd8e43225f34a90b78854043c44ea421e10af920404fc4ea421e249413f16900000001a7ffffd798c09bc4ba427e0000000cd7bbf1f643111f0857c216f0857c300000007a7fd7fff699137842de008788e405bc215f085bc215f00000000a69fbbef79888f9a5485bc215f0857c85a027e425013f0853c942021e100000003873e7cf9b2c08bc8ca429e60000000d8da7f37ef3111f13290a7842be100000003e3cf9f3e3cc08bc802027e265214f0857c0000001b9d7feffcde223e610af9094053c215f3240809faa5485bc4ca429e265214f00000006e3dff2f87f888f842be265214f0400000017b77effedde049e10af9134847c90a027e10af842be00000005dbbf737ef7111f31888a7842de10af842be275210f216809f9084053c83a029e10af842be6a1010f0857c912029e279013f0857c4ea421e875210f0857c0000001a0b1f82c9de223e275210f31688a79842be60000000cdebf77feff111f080000001b3efff6fd86241e10af8421e10af842be0000000ddf2ff7eeff111f13a9087842de10af9894453cc4a229e10af9094453c902027e625114f31288a79a5485bc300000000efd6fffb6f911f842be0000000d13aff5dc4f111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,6),(2,35)] 0 41 71 0x18af99094047cd52a42de00000005dfbef7fc03111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,6),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,6),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed6 : checkOwnerSeed 36 6 = true :=
  Free.cover_seed r36 (by decide) top6

set_option maxHeartbeats 0 in
abbrev top7 : Free.Cover 36 (Cert.seedSt 36 7) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,7),(2,35)] 0 0 15 0xd0a229e685114f324288a798a404fc214f212808f901404fcc00000027be1dddfbde223e180000000e1474a1a40c887c20000000f8f3e7cb8f38117929404fc8d2429e100000007d77efbd75fc087c00000037bef3defbfe223e241314f13c908789e4843c4d2429e279210f24c90b789a4853c94a427e6669214f00000008ce3df7defd888fa189a4853c20000000dab76edcab781179254053c4d2429e279210f13c90878600000000cdffefdddb226f00000005efbfe7a8ef888faa44857c4f2421e279210f13c90879214053c00000037befedddbfe223e180000002203d665060c883c35262223f0857c4f2421e405013f24c90b789a4853c200000003062c58b0638117898484fcc000000353effcf6976223e180000006b7fd7ffe60c89bc216f13c9087926485bc8d2429e405013f13490a7898484fc00000035befb5ff2be223e61000000003070e1c307c08bc4d2429e891215f24c90b7926485bc90a023e469214f313c908789a4853c4c2427e879210f00000005ec3bc7ea6b888f989a4853c81a029e6475013f300000001efbf77debd888f898484fc4f2421e469214f202809f980000000f7dbdbff6ec447c4d2429e6495014f13490a7980000000779ffbfd75c447cc4922029e00000000df7fe7fdef111f30053c48d2429e469214f13c90878000000017dfeb775dc447cc812029e6000000001f7f6ffdfb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,7),(2,35)] 0 15 28 0x641314f33490a799e4843cc014f21088a7901404fd53242de0000001b5b47efddff111f13c90878229e6485011f34c90b798429e699216f0453ccf2421e10a780000006f3dbe3575dc447c4c2427e669214f34890af9a6485bc842029e419114f34890af80000004f7c5dbff7fc447cc2a229e6a5213f0857cc2a229e415114f212808f901404fc82a229e699216f0800000006b777bbb95e243e60000001b1f5aeebdbb111f0453cd52229e699216f33490a79a54053cd3242de611114f00000005ef3ef7beef888f9a94453ccd2429e651211f33490a7999a4853ccf2421e669214f33490a780000006f1dfbbce6fc447c20000000b89712e24c5890f89024043c3402a121f05319808bc20000000009712e24c5890f800000000004004000c80000003fadcefc7bde04fe69d114f0857cccf2421e6685211f430909f80000006e7cfebef7ec447c4d2429e264054029e469214f202809f99a4853ccd2429e0000001bdf7f4ffcef111f34a88a79a54453c200000006efb7f5beed810f9064053d10a023e0000001bdb77affdff111f13c908789e4843cc922229e2405013f34888a79a44453c4d2429e60000001b5f5ee7b8ef111f0453c114f0453c8d2429e08a78229e08a799e4843cd3242de699216f0000000defabf5a66f888fa8c4c43cccd2429e489114f24488a791a4853c90a029e0000000bdf6eecfdff111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,7),(2,35)] 0 28 41 0x924c4fc4d2429e425013f25280a789a4853c90a029e0000000bdf6eeefd83111f130909f89e4843cc85a027e279210f0853c84a023e009f8000000477c3bbff70c447c300000001428e947481910f9064043c94a027e10b7840000001e5dfbefdd63021f0000000d6fbcf7fef1888f898484fc4f2421e269214f13c90878027e279210f00000008afbff6fef9888fa190a4053ccf2421e495014f0857c215f0857c30000000046fff7feed913780000002e7dff3dc76c447c300000004407acca0c191079a44857c215f13c9087901404fc802027e269214f080000000c18b162c18e045e261213f30000000d47bff3de5d888f860000001bd7edffed83120f085bc4f2421e251211f0047c80a027e269214f128908f80000006b5df6bff57c447c4f2421e635114f31a88a79a44857c4f2421e699216f0843c46a20000001fdb4fff69ff024f216809f9084053c014f252909f91a4853c80a027e479210f23e809f89a4853c4f2421e000000101a09e6fdeb111f3080000002183870e183e045e691215f34c90b7926485bc90a023e469214f313c908789a4853c4c2427e879210f0000000dec3bc7eaeb888f8421e6269214f0843cc210f300000005ef3f77defd888f9a6485bcc52229e279210f23490a7901404fcc00000027bededffbf6223e625114f33490a79894453c4d2429e669214f3202809f8229e600000001de3feff5f7111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,7),(2,35)] 0 41 71 0x24c809f89d4047d04f2421e000000040080100003200000005efbfb5ba01890f8904c53c852029e469214f20c80a78021e279210f130909f898484fc4c2427e00000013df57ef4c03111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,7),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,7),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed7 : checkOwnerSeed 36 7 = true :=
  Free.cover_seed r36 (by decide) top7

set_option maxHeartbeats 0 in
abbrev top8 : Free.Cover 36 (Cert.seedSt 36 8) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,8),(2,35)] 0 0 16 0x689114f34488a791b4853c912229e489114f33690a79a24453cd12229e600000037deebddb96f111f524989f9927485bc210f13690a791b4853ccca427e600000017d8ffdefbf3111f0c0000004d38299af006441e695215f23690a78000000df7bff7deffc447c4da429e188789f4843c4da429e10a789b4853cc014f240809f99b4853c0000000fbdbbb377be223e61201b0127898405bd002021e249d216f23690a789b4853c4ca427e00000037deed4fcaff111f344a90af840000000ede76f3a39f021f23690a789b4853c4da429e00000037dcffdeebbf111f413690a78421e295215f244808f91b4853c912029e00000017dcff5df3ff111f13e90878688ac443e10af89b4853c4fa421e269014f23e908789b4853d04c98884fc0000002cb9bfbef3ee223e18af842de69d216f53e908790b404fc8da429e49d216f53e908789f4843c4da429e265213f132909f89f4843c00000009bd5dbd317e223e27d210f13e9087a87404fc912023e227d210f113690a78000000177bec3fe9fc447c93a42de265213f12880b780000000f79ff7feefc447cc016f323c80a798000000077bf77f6f5c447c215f13e9087924404fc80a027e865213f000000002f7fe7fdf3888f988029e646d011f000000002f7f8f7dfb888f9840000000007cf9f3a7b022f3c4e111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,8),(2,35)] 0 16 28 0x641314f0453ccfa421e67d210f0453c214f0000001baf6fe7fdfb888f9874453cd3a42de6801010f120e88a79840000003cdde7ee3b7b121f30e88a79874453cc3a229e000000379eed1e737f111f32098a79aa484fc30000001f657bafdd7f890f91b4853c30000001f65fbafdd7f890f9a7485bcd3a42de69d216f0000001bcf73ef7c7f888f9ab4453cd3a42de667d210f30a88a78000000df3bef7feefc447cc3262be67d210f34e90b799f4843c114f33e90878000000df7bf77beeec447c4fa421e08a7842be08000000ff3bfbf76ffc093cd3a42de805010f32520e114f00000013af3d6ffdff888f88904043cd12225e641315f4448897800000002000000040c80000000020000400462000000394fff5d72df037f30c98af89f4843ccda429e26d214f333690a79814453c0000006db9ff3fd7de223e827d210f324e90b799f4843c0000004fbdf7b7f7fe223e641314f13690a799b4853ccfa421e10a79074053c10000001d6af5e3d5af81179a74043cd2a229e66d214f34a88a798000000cf5b3f2aebbc447cd2a42be610af8229e69d216f33690a79a44453ccda429e00a79244453c902027e600000027125fd5fbf7111f0453c114f333e90878229e08a78229e66d214f0d1158887c114f33e90878229e000000379eef93297f111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,8),(2,35)] 0 28 38 0x13690a7842be10af90d404fc214f23690a798029e481013f13690a780000001d7b7767ef4c447cc20000000fcd7febfd5d810f84ac4c047e2249d216f23690a7aa7485bc4da429e265213f0000001bcf76a7e57d888fa09b4853c210f34a90af8023e255211f0053c0000002f99febbf7fe223e639114f085bc4fa421e26d214f44a90af860000003fc6fd3ffbdf026f216809f9074053c8da429e46d214f0c0000007f8fbfbff7be04de405013f0c0000003b2f57eb76fe44de69d010f34e90b789b4853c30000001cebff79a9f791379a7485bcd2a42be295215f11182a300000004a0f599416b91079a54857c4da429e618000000035dcffee7bc88fc00000069255e05001e223e635114f34a90af842be26d214f13e90879a7485bc8fa421e26d214f11898000000016efff6efdc89bc0000006cb1bfbef7ee223e10878421ea9d216f0843c210f0843c210f0843c210f13690a78421e695215f0843c00000069b95dbd337e223e619315f31688a7a254857c912023eaad010f34a90af9a94043c4da429e69d216f0000001aef7d87fd3f888f98a4453cc82629e69d216f34a90af80000009f79ff7feffc447c4ca427e610af99f4843ccda429e425114f34e90b79094047c84a229e10000000b972e5cb872c08bc84a229e6600000027163ed77bd7111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,8),(2,35)] 0 38 71 0x1462621e255011f324e80a79104c53c000000000000080006400000017ceff9bf803121f30857d462621e26d214f51a809f88029ea49313f540809f800000001000000000c80000004e24bfbbf406243e26d214f320e80a7925404fc882629e491014f13690a7a064c57c35466223f13e90878000000de7bbe5ca40c447d43262be26d214f23690a791b4853d43262be26d214f54e90b7899484fc00000067bdd7bf7206223ea49313f3085bc216f23690a7842de00000015d8ffdffbc3111f0c00000069bfbfdfd60644de435013f20c8087927485bc20000001d6af5ebd5a1811791b4853c4ca427e00000036de3fd7fbc3111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,8),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,8),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed8 : checkOwnerSeed 36 8 = true :=
  Free.cover_seed r36 (by decide) top8

set_option maxHeartbeats 0 in
abbrev top9 : Free.Cover 36 (Cert.seedSt 36 9) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,9),(2,35)] 0 0 16 0x1840000007eddfff5f5fb026f556808789c4853cce2429e660000006fddffbdb5f3111f434090878964847c011f12c908f9244053cce2429e0000006fddf6b6f5ff111f54090878964847c4b2423e6471214f335090b7aa8485bc4e2429e681210f33890a78000001be577ef44bfc447d1492627e10b7840000005edffbffb5e3026f12c908f91c4853cc00000095bbff7f6fee223e6281210f55090b78964847c4b2423e4ad013f400808789c405bc8e2429e679114f000000366eb6ddebdf888f89c4853c4b2423e1087840000007fcdfffee7db026f556808791c4853cccc000000cfb3ff5fcf2e223ea49313f14090878964847cc4aa02de405013f12c908f8964847c4b2423eaa1216f300000016ceffd2e1ef888faa64857c4e2429e269213f312c908f89a484fc90a023e485013f00000006e65fddfaff888faa04843d00a021e259211f240808f80000003f77ee7fdbfc447c4e2429e259211f0c90e809bc4b2423e000000079dffb7f77f111f12c908f8964847c4b2423e499013f23890a78a04843c000000079bfa7eef7e223e259211f2409087a25404fcc00000003bbbf7fefae223e259211f33e52111f440908789c4853c4b2423e00a780000000171feffdfdc447ccc4b2423e000000001dffbff5fb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,9),(2,35)] 0 16 28 0xc4e2429e621114f21088a78000001bd777effdffc447d0c3a229e61d114f30e88a79ab484fcd5a427e61d114f30e88a79874453c214f20e88a79074453c00000086985f77effe223e18000001b76fdfbf580c48bc4b2423e259211f34090878964847cc32229e619114f00000037eafbdbf8ff888f9904c53c4b2423e259211f23890a78029e60000006fdd7bbbf7fb111f32c988f9a8485bccb2423e6a1216f23890a79a8485bcd02421e6a1216f35090b78a100900a78a121100000002b01d5c0c2ec48fcce2429e60000006f9d5dbda5db111f0c47c211f35090b78423e499215f33890a78423e60000006eddee9bf7f7111f51898878a04843cce2429e259211f0853c95a427e6259211f0453c000000d9bb5e3fefde223e8a31310f12c908f99c4853c95a027e809010f33890a799c4853ccb2423e0000002fd5e7bfe6df111f524989faa64857c215f34090878964847cce2429e681210f202809f8029e259211f12c908f9964847cc000000d4b9ff1765de223e608a79254453c94242de471214f24a88a79254453cd02421e671214f33890a79a04843cc000000debbbe5b89f6223e259311f412c908f98964847c4b2423e600000047dcbfb7f7ff111f40c53c114f0857c114f0453cd02421e259211f216809f8964847c4b2423e6000000624cbfbaf7ef111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,9),(2,35)] 0 28 39 0x10af842be10af991c4853cd54242de259211f55090b789c4853c215f0857c000000dd2bbf7a25c6223e8a49313f085bc20000002f2ffdffdaf181378964847c81a027e0000004a5dffbff7f3111f31409087aa8485bc4b2423e259211f256809f889c405bc8e2429e269213f000000364eb6ddfbdd888fa8c4c43d492627e63d114f31e88a78964847c20000003f65aff47be189378964847c4e2429e4a1216f0c000000ff03ffec6ffe049e18000001df3efdf7cfbc087c83a029e4a1216f12c908f8964847c20000003fe7ff9efbdf81378964847c802027e259211f12c908f8964847c0000000883432def5e223e259211f31c88a78a04843c4b2423e6255016f202809f8964847c4b2423e259211f35090b789c4853cc0000005b2bff4b87be223e699215f33890a78421e61087a0ab35109f8421e10878000001b722feefdffc447d100a021e259211f12c908f8000001bf77ee7fdffc447c4b2623e271214f12c908f860000006bdebf9fd7ff226f12c908f8000001be73fedfdffc447cc52229e8259211f20e80a79a04843d53242be6a1216f12c908f8000000bf75bcff9dfc447d0114f34090878229e10a78229e259211f0453c114f0800000003bb3ebfefb624de60000006fdd9f8f95d7111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,9),(2,35)] 0 39 71 0x1492627ea31310f10053d0c00000000010040000640000002f9d3b9ff003121f312c988f860000001fddf7ffb403024f22c908f9284053d52a027e009f8964c47c4b2623e269213f00000027aeef96e201888f8964c47c4b2423e259211f000000000120200001900000011f72feffd80c487d04b2423e10af8a04843d45a021ea39013f21680a790f4047c93a029e259211f00000031265fdf7b81888f990c4053d55a021e10b7842de0000006bddffbfb583111f40c0000008ab05335e006441e281210f0043c442021e2471214f080000007babff5fea86043e00000064d9e7bff7c3111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,9),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,9),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed9 : checkOwnerSeed 36 9 = true :=
  Free.cover_seed r36 (by decide) top9

set_option maxHeartbeats 0 in
abbrev top10 : Free.Cover 36 (Cert.seedSt 36 10) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,10),(2,35)] 0 0 16 0x9d4853d462621e69d215f34e90af9a74857ccea429e000000cfdbff7dafef111f524989f8a14843d50a421e89d215f248808f91d4853c90a421e485210f33a90a79a14453cc000001afb7d87dd3ee223ea49313f45189887929485bc214f13a90a79929485bc922029e675214f0000000fedbbb3b7bf888fa0a14843cd01a021e6405013f0000004fedf7b7d7ff888fa8c4c43cd4a42de885210f323a90a791d4853c20000007befdf7ee3f7810f986b0dc447e49d215f136909f998000003796fd1e737cc447c4b2623e475214f23a90a791d4853c48a02de475214f136909f980000017f6ebdfb96fc447c4da427e10af8a1803180000006b414cd7829c883c94a42de80d010f23a90a79224047c0000003bb3d6ffd7fe223e6a5216f136909f9a74857c0000003fb3feffdbfe223e1a42f110f90b404fc94a42de285210f123a90a79244043c8ea429e26d213f3300000007edda9f9579888f99274857c8ea429e00000007dbff6fef7f111f136909f91d4853c4a202de86d213f00000001eddfbff7dd888f9991d4853c00000003b7fefbdfbe223e875214f344290878000000036ffdffbf3c447c4da427e6475214f000000002dffbff77b888f99024053c48ea429e000000001bff3deffb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,10),(2,35)] 0 16 27 0xd6a229e10b79a9485bcd0a421e805010f23a90a79a9485bcd4a42de675214f34290879a14843cc3a229e6000000d3dbeb1b8ebf111f0453cc215f33a90a79a9485bcd4a42de805010f32080b784000000b6ddb7cdaf6f121f35290b79980000027367cd77bd7c447d093a42be10000001dd6eef773bbc487c8ea429e675214f35290b79854453c000001bfa7f6f75dfe223e6a9114f40857cd22423e6a5216f0c000001fdb77bfbdef6241e691211f34e90af9a44847cd22029e60000009cc97d77efdf111f435290b79a034043cd0a421e69d215f0000006fcdf73ff77f888fa042de08a79a9485bc50a421e675214f23a90a7a014043cd0a421e675214f34290878a74857cd0a421e000000d35abb7a66ff111f40843c20000007be1df9ef4f7890f99d4853c1500a024f550808799d4853ccea429e6000000dfd2ff376bf7111f14290878a14843c4ea429e6a5216f313a90a799d4853cc000001b7a7febf5f6e223e810af9254453c214f24a88a79a74857ccea429e000000dddb7f2fefdf111f432098a78421e69d215f24888a791d4853c000000bfa7faefdffe223e285210f13a90a799214843c8ea429eab1010f34e90af91d4853c30000007ba7ffbd776f913784000000991264c98327022f0453c4da427e000000dedbbe58a5ff111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,10),(2,35)] 0 27 39 0x32098a7a28c4c43c4ea429e10a790c4047cc4ea429e491014f13a90a780000007b6ddd9fbd8c447d050a421e680d010f3004fc0000013eb7dedfdfe6223e645114f35290b7a214843cc8ea429e108f8974847cc3586e223f35290b78974847c4ba423e6000000de1bf479cdf3111f31e88a79a74857c8ea429e475214f12280b79a9485bcd4a42de26d213f30000006fe5d7bf72df888fa08ac37109f842be28600c60000009ad05335e0a7220f35290b7a034043c210f0c000001efa7beffdfce44de0000009dd1eb7fefff111f451898878400000046403211808f121f14e90af80000027f67fdffbffc447cc2000000452c2971438b890f84b45c047e4a5216f348908faac4043c8ea429e6a5216f13a90a789b484fccc000001bfb36a7e57e6223e8675214f33a90a79a74857c30000006bed3fdfd7ff913792c404fc8ea429e6a5216f33a90a7a1d4853c000001bb85befd5fde223e10a79a9485bc30000005facbdffb77981378429e251016f0853c214f0853d0da427e000000dedb3f7be3fb111f32098a7aa74857c215f35290b79a14843cd4a42de685210f34290878894453c000001b3a67efbdfbe223e685210f435290b78421e621114f21088a78427e60000005fc3df7fefcf111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,10),(2,35)] 0 39 71 0xa31310f22480a789284053c000000beb7feffc006223e285210f136909f89b484fcd492627e00000000080000000320000004de9ffbfd401890f89d48000001bbb6fe7fd806243e249313f0043d47a027ea99013f24880a7800000200000800000c80000009fa7faefdc06243e285210f085bcc84a029e49d013f55880878a14843c216f50c98afa064c57c216f136909f80000035b6ef972940c447d04ba423e435014f114290878029e26d213f0000006dcdfe3ff741888fa924c4fc50a421e10af842be2475214f0857c90a421e10af842be000000d5dbec3fe9c3111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,10),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,10),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed10 : checkOwnerSeed 36 10 = true :=
  Free.cover_seed r36 (by decide) top10

set_option maxHeartbeats 0 in
abbrev top11 : Free.Cover 36 (Cert.seedSt 36 11) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,11),(2,35)] 0 0 12 0x4000000b9dff7fd4003026f55090af840000000a0428508143122f114a4a200000067abfcf7679f812789e4853c96a027e4b1013f224e16013f25280879244053c8f2429eaa9216f138909f98000002fd0e7b952fec447cd5242de10b7aa84857c20000003eebfcffe9d78137aaa485bd55242de241016f23c90a791e4853ccc0000005ba3fd7bafe6223e8aa1215f55090af89c484fc84a023e4a9216f202809f89e4853ccccc2423e00000027d5fe6f9bb3111f138909f860000000f97fffb9d7f226f55090af89c484fc20000000bebdfdeeef7810fa0a404fc82a029e801010f1138909f91e4853d55242de271213f55490b7989c484fc0000003ea631aea3d6223e4a1215f20e80a791c484fd10a027e871213f430908f80000003f5fbbef7bcc447c44a118c00000003aff7639e7e44be49d013f123c809f980000001f5ffbbd7dec447cc81a029e889210f138909f80000000f5ffbff3eec447c4f2429e889210f0053d112421e600000000d7feffdf9b111f438909f9886000000001bf7efdfab222f000000004bff7feff5888fa0888000000011ffeee7fdcc43c8e2427e861211f23c90a791e4853cc00000000affdbf8fe6223e271213f438909f9094047c8f2429e0000000017deffddfb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,11),(2,35)] 0 12 19 0xa31310f080000027db3ef9f3006243e189faa84857d55242de4a1215f04000002bd3af5cb97ae045e4a1215f344908799c484fcd2a229e671213f00000091ebff37e79d888f86000000fddbf7e7c003222f413c90a78421e641300000066caaff0cdbd9137849c2c047e6a1215f202809f9a24843cd22229e640000009fc7fec74fdb111f55490b78629e8279214f25090af8429e4b5013f408808791e4853d55242de4a1215f3330908f9984847c0000003fad19f7bf66223e8aa9216f08000001f78af9fbaf3624de4a1215f144908792d404fd54242be479214f23c90a79224843c512421eaa9216f55490b789c484fcd12229e6671213f000000dfa98c6aa9f5888fa8c4c43c512421e241314f0c000001fba7efddbf7e445e1ad39111f9284857d55242de405013f13c90a799e4853ccccc2423e000001a7d5fe6e9bb3111f1449087a924c4fd154242be180000073e5fffec7dfc89bd55242deaa9216f08000003ff3ff9fe8ffe043e479214f13c90a7998000004b747faf57fcc447d154242be1ad39111f86000000fa57d3be9df7221f13c90a792d484fc8f2429e4252000000fde7ef3f49fb810f901404fc512421eaa9216f55490b7aaa485bc4e2427e6000001bf439ee50bfb111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,11),(2,35)] 0 19 26 0x114f40c000001fb37efdfbf76445e6a1215f040000039eafe3ddbe7e049e6a9216f0960a808fc24e16023f33c90a799a184847c0000033f0eadffbab6223ea31310f35688a7a284857d55242de18000002ff5fe5ff7fcc483cd2a423e695211f35490b7aaa485bc80a027e279214f334a908f9a224843c0000036b21f5ddbdc6223ea31310f35488a7aa84857cd12421e08000003ff5a77fb4ffc093ccf2429e679214f35490b79aa485bcd5242de679214f344490879a224843c0000036b21f9ddbdc6223ea31310f35288a784000001568d5ab54ad3122f35090af82000000b142c48b162f022f344908799e405bccf2429e6660d114f000000cfc3af7feead888faa84453ccd108880000035d9afed7b686243e661211f0c0000037bafbef7bf7e241e679214f35090af99b405bcd5242de08000007f377fc7e7fcc093ccf2429e679214f35490b799e4853ccc0000037cabf83f83d6223e8279214f34e88a7aaa485bccf2429e10879a24843ccf2429e4b5013f23c90a7849c2c047e489210f35490b7999893445bc0000013e0e3d6fae96223ea49313f455490b799e4853c3000000f6ebafefedff913791e4853c24e16023f35090af89c484fccf2429e66000001acd7fc5fd7b3111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,11),(2,35)] 0 26 33 0x32098a7aaa485bc3000000e7c9fffdcfbf91378a24843c20000007be9dfdeeef7810faa84857c92a023e479214f212808f8a24843c8f2429eaa9216f138909faaa485bcc4e2427e000001bf5318d753eb111f31888a79904c53c862229e689210f34490878421e6a9216f25a809fa044043c94242be6a1215f55490b7a184847c4e2427e0000009b858efbdff3111f0453c114f0853c210f040000039eadf3ddbe7e049e1a70b011f9aa485bc214f34490878429e660000009fc6fecf4fdb111f324989fa28c4c43c852229e6a9216f35090af802de6a1215f33c90a789c484fd112421e271213f00000091ebbf3fe79d888fa042de625114f31288a786000001edd71fffdbff226f31288a782000001ff9fbcffc7ff021f35a909f8427e109f998000006b35ef1ff5ecc447d0d72229e86a9216f34490878421e6a9216f35490b79aa485bc84a023e6a9216f35490b79999884453c0000013e0e3defae96223e6b5114f324989f860000006bd7effcd7ff126f55490b79aa485bcd5242de08000003ff5fbaff57fc087c1000000feef77dfeffb812791e4853cd4242be100000057f7ebffa7ffc09bd55242deaa9216f3444908788f48000000003ddffbbbb6241e000000bfd1ea9c8eeb111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,11),(2,35)] 0 33 41 0x1462621e10afa90404fc215f144908792d404fc215f23c90a7906404fc215f0857c4f2429e289210f138909f842be000001bb5318d75383111f51898878a24843c482629e265074029e10000007f637ffd67f0c093c82a027eaa9216f004fc4f2429e279214f3000000d2eaff37cdc1888f8a24843d492627e8aa1215f0c0000039d2ffff73ec644deaa9216f21880a784000001fe9ffcffc7e3021f24e80a789e4853c00000259a3fd7bbfc6223e81ad39111f86000000fa57d3be9df3221f130908f92d484fc8f2429e100000077d7f79fe7fcc09bc013f14490878984847c4f2429eaa9216f13c90a78000006fd0e7b952fcc447d48a229ea4930000005fcfbfe7cc01891fa2924c4fc3000000e28f35f9af81910f8a24843c3000000f6cffbcfefe1913786000000ff97dffddfeb026f13c90a786000001ba9dd7ee9f73021f14490878864043c96a027e4a1215f25090af8aa405bd562021e279214f25090af9284857d14242be271213f3438909f80000040640998d7acc447c210f15490b7842deaa1215f08000003fb8ff3ffb75e04de6a9216f55490b7990405bc8f2429e279214f3300000096e0ff5eeff9888fa218e4453c200000050282814040b811f9a84857cd5242de405013f13c90a789e4853ccc4c2423e000001a7d5fe6f9bb3111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,11),(2,35)] 0 41 71 0x153032310f1413680b7a8c4c43c310f00000004000008000190000002df5febba000c487d04f2429eaa9216f138909f8421ea41013f22c988f8aa7404fd492627e00000020002000000320000000f838f7be801890fa8c4c43c872029e279214f25280a7a8c4c43c0000002400000010064000001acd7fc7fd003121f5189887860000009cddfffd5803026f524989f90e4053c3000000af4ebd7ae4018117800000030000200400c800000207affcff9806243e18000003b76fdfbf000c88bc216f085bc013f524989f842de000000401801000003200000047e3ff67a701890fa060000013580a66bc103220f2148087aa84857c014f25a809f891e4853c8f2429e419315f13c90a78a24843d14242be000001b79294f9de03111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,11),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,11),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed11 : checkOwnerSeed 36 11 = true :=
  Free.cover_seed r36 (by decide) top11

set_option maxHeartbeats 0 in
abbrev top12 : Free.Cover 36 (Cert.seedSt 36 12) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,12),(2,35)] 0 0 18 0x6b8ec447e108798421e68ad216f0843ccc000002ff9f7bee6dee223e27d214f0843c34c66221f12680b79ab485bccfa429e610879800000dfe3ff7ee6e5c447c4ea621ea49313f0843c210f0843d55a42de10a78421e47d214f0843c300000105235e0a46bd8107aae405bcc000006ce8a59fb7fee223e10878421ea49313f40843d54a42be1087aa94857c210f30000001fa7beff5dfb888f8621eaad216f0843c210f0843d55a42de10878421e18000001af05335c0a6c883c4ea427e60000037dcefc7d17f7111f433e90a79294857c95a42de47d214f0843c210f30843c000002ff9fe37f2eee223e10878421e275213f55690b798429e10878421e6275114f0000001da6fefbd7bb888faab485bc213f0843c210f3330000003fe79affdafb888fa2924c4fc210f132908f8421e10878421e10878421e47d214f0843c30000001f6fbfbfd9df911fa1d484fcc0000001997faee27ae223e10af8421e108789d484fc8fa429e601010f330000000b87deffdedb888f8994847cc8fa429e10878421e265211f0000000767faffcf7b888f8600000006cf7f7fbf3f223f43a909f927404fcc0000000f9ff9ff7eee223e10879980000000f3ff7fefedc447cccc000000039ffbff7fae223e265211f432908f98421e00000000cbfdffbfe7111f33445e111f30843d0fa429e000000000ffdffbff3111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,12),(2,35)] 0 18 30 0x31488a78421e108791f4853c210f33000001bfe7befbddf9888f8421e108798421e10879aa94857cd5a42de6ad216f0453c200000000cbdfedcfe7891f99800000df72e77e4df4c447d0c210f0843cc4ca423e0000037fcfdcffbfe7111f0c43c210f0843c210f33e90a799994847cc000006ff97dbf77fa6223e8699211f0843cd5a42de10878421e67d214f000001b7e7d2ffdffb888f8421e810000009fd4fee7e73cc487ccfa429e80d010f0843c8fa429e10878000009fd3f87feffdc447cd55a42de6ad216f35290af99f4853cd5a42de10878421e08a798421e0000037bcff97c3f97111f35288a78421e18878421e1087a294857cc1a229e0000034fcffcffbef7111f432203e314f23e90a784b804041e6ad216f55290af99800000dff3ef5fecfcc447d0210f434e88a786000001fbd7ef9fbf03222f34e88a786000001940eb3283d67220f0843c8fa429e108799f4853c210f00000039a7eedbdefb888f8621e10879a044043cccc0000067f9fbbbf7fe6223e827d214f0843c210f0843c1000001fecff6f797fd810faab485bc210f0843cd2a229e640000037dcfe56d1fe7111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,12),(2,35)] 0 30 42 0x4fa429e1087a8b4043d572021e27d214f0857c000006ef1ffbff3606223ea49313f0c43c210f0843c210f21480878029e108791f4853c430000014c8d3a74c9c18117a064c57c000006c68a59ff7f06223e10878421ea49313f40843d54a42be1087aa94857c210f0000001ea7beffdde1888f8621e265211f0843c210f0843d55a42de10878421e18000001ab05335e0a0c883c4ea427e0000037ccefc7d97e3111f13e90a79964c43c30000015fa7bffbdc01911fa0a9f2118a79294857c972027e108791f4853c8fa429eab9010f55290af91f4853c210f0843ccc4ca423e0000011f470dd7ac63111f413e90a79294857d55a42de429011f0843c210f30843c000006ff1fe37f6ee6223e84b9213f0843c210f333000001bfe79affdefb888f8421e8641314f0843c4ca423e10878421e10878421e10879ab485bc210f0c000000fdaefeff6f7e447e1087a1d484fcc0000069987faee27ae223e18878621e1087840000036ed9bb76addb022f0843c8fa429e660000017fcbbdbfbfb7111f0843c114f30853c214f0843cd5a42de10878994847c000006fd9be3f73fee223e4649313f0c0000079d9dffdf3bfe44de108784000003eb9e5dfaafd7021f23e90a79ab485bd54a42be60000017fcedcdfbdf7111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,12),(2,35)] 0 42 71 0xc4fa429e188790f404fc952029e0000017bcbfdff8003111f0c43ce240000027fcfbdffa003121f0843c310f0843c210f00000106080100000190000001cd3f77dec00c487c310f330000000000100000019000000cff3f77fee00c487c216f0c43c216f0c4fc310f40c43c00000100201400000640000035dcfe56d1c03121f15290af8621e610878029e10878621e0000036ecefdff8e03111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,12),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,12),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed12 : checkOwnerSeed 36 12 = true :=
  Free.cover_seed r36 (by decide) top12

set_option maxHeartbeats 0 in
abbrev top13 : Free.Cover 36 (Cert.seedSt 36 13) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,13),(2,35)] 0 0 19 0x51898878a04853c4d2423e10a79a44843c922421e1af3d111f9ac485bcd02429e000006f9dbfa6f77ef111f524989f92f484fc902429e481214f34090a7a244453c00000dffbde7eefede223e18a7a28c4c43c215f1489087aac485bc210f33c80b79204853d56242de66000006269ffbab7eef111f355890b78421e4bd213f40880879204853c902429e481214f4489087800001bf67b6ee5ffbc447d0502429eab1216f25890b79204853c2000002ffa7fdbf2dff810faaa4857d56242de291210f34090a799a1e484fc00000defabe7e0fec6223e281214f40680879244843c902429e100000000059b364cd9c48bcc000005ffbfd7ee7fce223e231310f25490afaac485bd56242de495011f24090a7aac485bccd02429e000000ffcbb9bf5eef111f148908792c485bc8f2427e6479213f30000003fef9ddfb7f7888f8a44843c95242be479213f24090a79204853c4f2427e279213f148908798000001df7fc97d5dbc447c502429e1087a244843c213f24090a78a44843c0000007b35f7fef7de223e281214f25490afa244843d0f2427e0000001ddffbff75ef111f30c0000001fb7fbfaf5ee44de891210f00000007effdffbd77888fa244843cd122421e600000006dffbff7b6f111f43c909f9a44843ccda02de479213f24090a7980000000d7feddcfebc447cd0f2427e891210f00000000effdefbfe7888f9984447c010f3300a111f33300a111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,13),(2,35)] 0 19 30 0xd82229e6b1216f34090a79aa4857cd6242de691210f24090a7a22000001ff77dbdfdffec847c200000244891220089189179a44843cd6242de6a9215f330000037daeb4bb8ef5888f9af4453c216f32098a79a04853d022021e691210f34090a79ac485bcd22421eaa9215f31288a79800001a7f5e66ecefbc447cc82629e681214f0400000faebd37eabf5e043e481214f35890b799998000019ff7f6dfd778c447c44400000d7fb7defec006221e681214f35490af9ac485bc24a2e021f35490af9ac485bcd02429e6000006ffc7abaf7bef111f3348908799a04853cc00000dff9fe7fcffde223e88269211f0800000eeeb777babdc6243e1000001b766dcbb56edc08bcd22421e6b1216f34090a7999800001b757fc7f5b7ac447d1552229e1290f011faaa4857cd02429e6b1216f35890b79800001bef7fe3bcbfbc447d0d5242be80d010f24090a784000007df9ffaf77f7f024f34090a79a04853cc00000dffbdc5feafde223e88691210f34090a79a04853c902429e491210f34090a799a04853c45a22de000006dfce5b7f7acf111f434e88a79a74453cd22421e691210f093818493ccc00000cf5bff75efede223e6291210f1489087aac485bccd22421eab1216f55890b79a04853cd22421e000006ddd7fbd677af111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,13),(2,35)] 0 30 43 0x857c882629e10af800000000042000000c800000ddfbde7eefc06243ea49313f45189887842be291210f0843cd7a021e481214f14090a7980000189a7feebdf80c447d156242de10879074043c4d7a021e495013f14090a7800001be67b6eedfe0c447d0502429eab1216f21880a79204853c4d2423e269211f134908f8a44843c4d2423e000006f5d5f3f17f43111f432688a786000006f2df97fc2003121f0843c502429e819010f24090a79204853c849908c53c902429e481214f330000007f478dd7bd71888f8a04853c93a023e491210f14090a786000000004fdfbf7ee3222f0000037faff5fbbff1888f9914453c95242beab1216f55890b78421e10878421e6869211f0000037fc5dcdfbf75888f98c4c43cc7a229e6a9215f24890879204853c902429e6a9215f35490af8a44843cc00000def9fe4bebede223e18000013ef5fbf7c800c48bc96242de6b1216f05487808fc902429e6b1216f330000037febb9bfbbf3888f860000067ddbefdf6003121f0453c114f0853cd6242de10a78429e610a798000019f54feffdd7ac447d0d6242de481214f0c0000007fb3fbfaf7ee44de6891210f0000037feeedffbd77888fa18b4453cd6242de6a9215f24090a78427e6000006fecefaff7bef111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,13),(2,35)] 0 43 71 0x88a41314f0000000000000080019000000bff7feff0000c487d04882629e800000000010000000320000027fef71ffa001890fa8b4043c85a029e2800000020002000000320000036fe72dffb001890f9104c53c502429ea55013f25680a78a9a1918878000019eb7fefbdc00c447cc216f51898879842dea31310f085bc216f0000000004000000019000001a775fef59c00c487d462621ea91210f552809fa924c4fc0000000000000800064000006dfdff2fb7c03121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,13),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,13),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed13 : checkOwnerSeed 36 13 = true :=
  Free.cover_seed r36 (by decide) top13

set_option maxHeartbeats 0 in
abbrev top14 : Free.Cover 36 (Cert.seedSt 36 14) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,14),(2,35)] 0 0 18 0x14a9087842deab5216f14290a789b4847c52a421e4ad215f14a90879254843d56a42deab5216f55a90b7860000016fdafff6dff7226f34a90879a14853cc00001a671feba89ebe223e18a792b4857d56a42de485214f55a90b798229e600000dff8ff7eaff4f111f5189887a19214853cccc000019ff3eeff9ff9e223e818000019f67fff71efec89bc92a421e1000001ffa7fd7f8bffc087cd0a429e4b5216f45690af98000017fe7dcdf9df7c447cd4fa427eab5216f23e909f99214853c56a42de485214f14a9087a1f484fccd2a421e000001ef9fe5f0be5f111f14290a786000001fb9fdffedff3221f55480b7aad485bc90a429e687d213f33000000ff4ffbff272b888faad485bc213f25a90b792c404fcccc000001ff39affdcfbe223e8a95210f44a90878029e495210f300000017cfdbff7bef888f8600000027ddfbfef803223f24290a79214853cd15a42be87d213f44a90878000000be7ddf7bcf7c447d0fa427e885214f20c80a79214853c52a421e18000000777fff71e7fc89bd10a429e60000001f9bf5f65ddf111f44290a799a1f484fc33606221f000000078ffbff3f6f888fa1f484fcd012021e895210f00000002cffbff7faf888f9a1f484fcc52a421e6000000039bf7beff9f111f30853cc000000032feffdffbe223e662712000000004fdffe7fb7813798000000027fdffbfd3c447cd0da423e66000000001ef7feffd7111f33320e111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,14),(2,35)] 0 18 28 0x62de695210f334a90879ad485bcd55a42be685214f35a90b79ad485bcc42229e6600000df78f57e4df4f111f40400001fed1fdda9ffb6049e685214f040000177fbecffdddfe049e6b5216f55690af9998000037fe7b9ffb3f1c447cc82629e886b1114f55a90b78421e4ad215f260909f9ad485bcc000001fa3beffddfbe223ea49313f45690af9ad485bc20000071e2c78f163c189179a14853cd0a429e685214f35a90b799214853cd0a429e6b5216f34290a78000037e8738beb7f7c447c552229ea49313f34a908792d485bd02a021e295210f34290a798000036fe7ad7fbff6c447cc114f34a90879214853cd2a421e12c0d01279ad485bcd2a421e685214f34a90879a14853ccc00001bef3f2968ff3e223e6a1114f34290a7a044043cd6a42de485214f24290a79a54843ccc12229e00000dff9fc67edddf111f524989f9a54843d56a42de485214f34a90879998000037fe7fde7bbf2c447d050a429e18000035fe5fef6bffac89bd56a42de485214f33000006f7c7fbef7bef888f8627e8a95210f55a90b78a54843c214f14a908792d485bd02a021e1800003af56bd7ab5ebc08bc4e202de600000d9d94b3eeffdf111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,14),(2,35)] 0 28 39 0x2904c53d030000073e4fffee7df191379254843c30000075e2d7af56bd181179af4043c942029e6ad215f3000002ff4fb9bf7be1888f99ad485bcd6a42de8ad215f355c80879ad485bc210f0843d0fa427e610878000037bc7f97c3f94c447d0d5a42be1aa11011f9ad485bcd5a42be687d213f33000006ff4ffbff3729888fa192d485bc92a421e485214f343e909f98000037fe3dcffbfe6c447c214f0853d462621e08a786a0dc443e2b5216f35a90b786c0fc447e10a78429eaad215f0853c214f000000e68bbbef7bef888fa1ad485bcd2a421e695210f35a90b79214853c52a421e18000019f76fff71effc89bcd0a429e6600000df79bf1f65fd7111f31888a798c4453cd0a429e6811010f360909f9254843cd6a42de6c1213f08000000030a7851c29e243e00000dfb1dc7ee7fdf111f0c5bcc20000067cef3eff1f61891f9ab4857c90a429e6b5216f24290a7a254843c000013fb3d2ffdffbe223e6685214f24290a7aad485bcd2a421e66600000dff9f77f2fe5f111f34290a78229e8649313f35a90b79ad485bcc214f35690af9a14853ccc4a229e6000008ed17b7defddb111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,14),(2,35)] 0 39 71 0x2924c4fc50a429ea4d013f22098a7a924c4fc0000004708000000064000004dc1af7fe0003121f52098a7a924c4fc016f216286014f22098a7800000000010000000c80000137f3d6ffd0006243e285214f14a9087aac404fc962029eaa1013f524989f8a14853c000000000080900006400000df79f95b44003121f524989fa8d4043c5552027e00000000001100200320000067fcfe37f6001890fa924c4fc216f262a2000006bfcffbef7001890f8029e6844c400000dbf97f7fef003121f524989f842be445014f0857c215f122098a7aa9404fc000000801000000006400000d9d94b3fefc03121f14a9087842deab5216f5189887a8c4c43d52a421e43d014f25880a7aae4043d462621e285214f55a90b7a888000007bf77dffb680c84fc000000000000002006400000d238ff5dc4e03121f51898879104c53c90a429e441314f14290a78000037de3fdfbbfc0c447c52a421ea41314f340c808798000033ee7ddffbfe0c447c3000006fe4ffffc20018907842dea49313f414290a78600000becddf7fefbc3223f04000017fa3effc5df86049eab5216f25a90b79284047c92a421e1aa11011f9254843c50a429e415013f55a90b78a54843c50a429eab5216f14290a79214853c4fa427e285214f55690af89f484fd12a421e600000d248bc0a00b03111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,14),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,14),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed14 : checkOwnerSeed 36 14 = true :=
  Free.cover_seed r36 (by decide) top14

set_option maxHeartbeats 0 in
abbrev top15 : Free.Cover 36 (Cert.seedSt 36 15) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,15),(2,35)] 0 0 19 0x289214f14490a7a22ae485bcc532421eab9216f334a88a79a54453c000003fcbfdfcbef3e223ea49313f25890af92e485bc96242be489214f24490a79264843d57242deab9216f14c9087aae485bcccc000037feab17aa7f1e223e8a99210f314c90878429e489214f25890af9840000000346cd99366f122f0453cc000027fe1ddff3dd6e223e884b1215f55c90b79224853c96242be6000003ff1f6ffcffbf111f52c988f8a24853c3000003fbafdffebff1910f92e485bd02a021e18000019df7fbdf1bffc89bcccc000007f6af5ffafe3e223eab9216f14c908784ac4c047e489214f55c90b7aae485bc2000000b5e7ffde4bef81379a224853cc000007febf9ee33f1e223e249313f140909faae485bc912429e489214f3334490a7980000077d3dbff76cec447c4e2423e8b1215f4068087a014043c912429e8b1215f44490a78000003dd7fafd6befc447c912429e8b1215f44c90879074053d132421e0000007f4eeffdf7bf111f33440909f9a24853c0000007ebfdffbb77e223e6425010f52c323000000066bc14cd683810799224853c912429e60000001f5fadddfdbf111f0c0000001e9fefebfda644de41d014f24490a7a264843cc0000001ebfdff9dd7e223e299210f24490a7980000001d7fbff7fcfc447cd132421e6899210f00000001af77deffdf888f8a0484fcc532421e000000015feffdff9f111f3330c00000000ba77d3be9e443e000000005feffdff8f111f30053c90a029e889214f3000000002ff7de5fdb888faa0484fcd112429e000000000feffdffbb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,15),(2,35)] 0 19 30 0x4335c90b79a64843ccd32421e6600000bff5e6fbdfbbf111f435e88a79a94847cd12429e489214f35c90b79894453cd12429e00000bfe5faf7ddfbf111f434c90879a24853cd32421eab9216f34490a79a64843cd7242de6b9216f30800000003b3b7fbffa624de600001bff57cf4cdf8f111f55a88a7a042be299210f35c90b79a24853c2000007f6afb5fc2fed890f9224853ccccc0000357ebfcf797766223e8641314f138908f9a24853cd32421e689214f34c90879224853cd32421e600001bd15fa5fdffbf111f44334c908799a24853d102427e600001bbf1febbdfbbf111f40400001dbebbb3db76e6049e689214f34490a7820000177f9eedf5ddff024f300000dffacf6feffdf888fa09952118a79a24853cd6242beab9216f25c90b792e485bc912429e6299210f34490a79a24853cd6242be60d114f300000dfc2bc76aebd7888fa221ac4857c912429e499210f24490a79224853c2000000f7a7bdbccdef890f99a24853cd12429e00001b3f5eee3dbabf111f454c908784000002fe17f0bd85f3121f25c90b7aae485bd57242de489214f34c90879a24853cd32421e66689214f44c90879800006f7d7dacd4e8ec447d56242be299210f14c90879264843c932421e600001bff5f6eddffbf111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,15),(2,35)] 0 30 40 0x221ac4857cd7242de489214f21a808f9800004ff47dbff7fe0c447d4b2623e6b1215f0d49c8887c97242de10878600001e76dfef7cefe3226f33300000dfd2bd7feff81888f8621e6299210f09589808fc912429e6b9216f35c90b7840000016b4fffbcd7d3026f344490a79800002ffd7f3dc77e0c447cc82629e8649313f0c000038a4052e297146443eab9216f24490a79224853ccd132421e000013df0f6ffdfb3b111f32098a7a0429e899210f0853cd7242de899210f000005ffa7777effdf888f98e4453d0d32421e6b9216f40a80879224853cd7242de299210f540909f800006bfd56bff57efc447ccb2623e6c5213f3426808786c04c041ea00001e33083c6410fb3000000a669c14cd78381079ae485bcc912429e6c5213f362909f8a64843c213f3300000df7adc6aebb5f888fa0600001aff4df7f5ffd3226f35c90b784800c04de489214f34c90879800006ffd75bff3befc447d10d6242be61d300000f7fad7efefaf989079ae485bcd7242de655016f24490a79ac4857cd32421e00001bbb5aaefdefbf111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,15),(2,35)] 0 40 71 0x1482629e552000005ffaff3be0001890f84000013bf1fefbd0003121f1409000006ffd67bff6000c487c88a908c53c882629e4b1215f22098a78a24853c532421ea31310f00000200440800000190000067e15e3f57000c487c892627e10b79e2910000068fd7bbaf6800c487d0cc532421e6000000000100114003200000dbfaf77f25001890f842be449014f25a80a7927404fc000000000100000006400001bbf5f6efdf803121f14490a78a24853d0512429e6a31310f14490a79800000800000000000c8000003bcbfdfebe806243ea49313f524989fa924c4fc882629e441314f55c90b7aae485bd502427ea81213f0000000001200400019000006fbd562f54f80c487d14b2229e6289214f0853c912429ea99210f30c57c000027ee1ddffbdc06223e88a49313f54c9087a8c4c43c512429e819315f40c98afa084043c872023eac5010f55c90b79af4043c3000006506acca0f58191078a64843d57242de180000734f1afcd7e60c887d57242dea99210f140909f8a0484fc502427e600000b4a55c3403683111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,15),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,15),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed15 : checkOwnerSeed 36 15 = true :=
  Free.cover_seed r36 (by decide) top15

set_option maxHeartbeats 0 in
abbrev top16 : Free.Cover 36 (Cert.seedSt 36 16) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,16),(2,35)] 0 0 21 0xa49313f455e90b7840000021c10e0830433121f30880b799800009ff97f7eeffdec447c314f0c53c96a42be4b5215f0853c214f24e9087aaf485bc214f55e90b798429e000035fedb0fda7d7f111f4085bc314f414e90878429e10a79274843c93a421e4b5215f0853d13a421eab5215f14e908798429e000034de8ede89bf3f111f524989fa924c4fd0214f14e90879274843c214f08000000bb3ddbe6cf76243e691114f00001b3e6fefb9fbbf888f8629e1087aad4857c97a42de10a784b804041e66000017fcdf5df9ff7b111f325a90af8600000dfcd7fffaf9e3226f0853c214f0853c214f33000003fe6fef755faf888f84000007f29f95f82fe3021f542909f92f485bc93a421e811010f0853d57a42de10a7aaf485bcccd02229e10a7800001ffb353f29f17c447c214f0853cc214f0853c214f0853c000007fdbbb3f73efe223e10a78429e10a78429e6000001dedfdffbdf77111f0853cd13a421e6000000fedfdffbe77f111f30853cc000000fdbfbff7eefe223e610a79840000003fd7febbf1ff021f442909faa1484fd53a421e0000003edf9fabfb3f111f442909f8429e89d210f0853c0000003dbfbff7faee223e10a78429e60000000edfdffbfe7f111f334c6e111f333000000016feffdff9f888f9998000000037f7feffd7c447d10e838847ccd858447cccd858447cc214f3616111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,16),(2,35)] 0 21 32 0x18a78629e10a79ad4857cc42400003ffec9fffbd3e3120f0853c214f0853c214f0853c214f3300001bbc6aefd5fdad888f8629e866bd216f335e90b799800009ffb6b6feffcfc447c314f0c53c214f0853cc214f0853ccc00006df9bebfd7dafe223ea49313f40853cd3a421e10a78429e6bd216f55e90b78429e69d210f35a90af8429e66875211f00001a7f6f4371d7af888fa2042be100000ff5b677feebf8c49bcd7a42de10a78429e60000277e5adffbff7f111f30c53c214f0853c15e26024f334e90879980000dfbb5e3eefbdfc447d10c214f34e90879af485bc214f00001bf76debfddfbf888fa2ab4453c100001ffd4ffda9fff181278429e080000fbf37f6e6fefcc093c214f0853c214f442909f98429e000037becfdaf8fe3f111f455488a7a18429e10a78400003ff7dfbdf9ffef021f30400006fefbdf9f7bfbe049e69d210f35e90b79a74843ccc214f00001bcf6e8e39be3f888fa0429e29d210f14e908792d4857c214f30853c00006efdbf9df7eede223e8abd216f14e908792f485bcd57a42de1b243111f84000001df97ff7b9f6f126f344e90878429e000037fedcdd5bd777111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,16),(2,35)] 0 32 43 0x524989fa924c4fc214f524989fa924c4fc314f11400000037efdf7ddb019887800000200000000000c800006cd9bfbef7ec06243e18a78629e818a7a8c4c43d56a42be180000ff4b5fed6bfc0c093c314f21e80a792f485bc97a42de180000f3df7e7fefcc0c093c314f25a90af9274843c35476221f55e90b7aad4857c314f15a90af8a1484fcc50a427e6000014964cc442ce03111f440843d03262be4bd216f0853c314f300000bfc6faefdff81888f98600003dfcd7fffbf9c3226f0853c214f0843c214f300001bfe6fef75dfa1888fa06c90c447e821010f40c80879af485bc214f35e90b78429e6bd216f3314e90878429e000037fecd4fcafc43111f0853d1492229e10a78429e610a78429e10a78429e000007fe5dd9fbdf73111f4325e90b78a74843c214f308000000070e1c3070e6045e000037fe9bdff9df7b111f40853c214f0d60a808fc214f35e90b78429e66000037fecbdfb96f7f111f31c88a7a19a74843c214f364909f9b2484fc214f0c00007fdfaeff77ffbe443e6c9213f364909f8427e109f9a74843c00006f7d8f2e52fe7e223e8818a7a1af485bc214f0c00007bb5b7bff76fc644de10a784b054047e6bd216f344e90878429e6000027325bddfbf773111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,16),(2,35)] 0 43 71 0xc53c314f0c53c314f0000020000000000019000004ffb7f7fa0000c487c314f549000009fbb6f7fe8000c487c314f0853c314f0853c314f000000008010000001900000defb3f7be0000c487c57a42de2a49313f15e98b7a924c4fd000001042014100000640000339edd1e730003121f0853c96a029eb4d440000357edfcffbc003121f54e90878429e18a78629e10a7800002004008200000c800006dfcb9bee78006243e818a78629e18a7800004000000000000c800004efcbfbff7e006243e18a78629ea9d210f25a90af8429e10a790a404fc314f0c53c0000000000200000064000035bedb0ffa7803121f085bc314f0853c214f222808fa924c4fd462621e18a7aa74843c0000100200408000064000034de8ede99bc03121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,16),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,16),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed16 : checkOwnerSeed 36 16 = true :=
  Free.cover_seed r36 (by decide) top16

set_option maxHeartbeats 0 in
abbrev top17 : Free.Cover 36 (Cert.seedSt 36 17) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,17),(2,35)] 0 0 20 0x222a84843c300003ddbefdfebb781913798400004affd95fd72bff024f356090b7aa84843cccc0000dbabbe3fadbd7e223e8180001ff777bff9ffe0c887d58242de491214f080000050a1428402146245e68a1210f334890a780001bff776ff9ebb3c447c314f0c53d462621e2a1210f5509087ab0485bc2000015ebc7af58bd7b8117999800009eb77efbcfdbbc447d482629ea41314f08000016fab7d5aaad86043e1ad17011f9244853ccccc00000ffbbf6febbc7e223ea31310f55090879284843c942421eac1216f24890a79284843cd7242beaa1210f3000007beef92fa7b7f888fa2b0485bd482629eac1216f56090b786000006fd8fdfb57bc3024f08000009d3a74e8c3a76045e491214f56090b799a204453c000004d3bf75eeddde223e66491214f45c90afaa84843cc000007fbbf7f8f3dfe223e88b9215f25a809f9244853d142421e6000001eddfaff79eff111f3308000000122fddefc4de04de000000fddfbff7eeff111f13c908f99a244853d542421e0000005ddfbff7f2ff111f45090879244853cd122429e0000003ddfbff7fadf111f325090879860000001eddfbf7eddf222f0d100888fc0000003baf7fefd9fe223e61a201111f9244853c0000001bbb7feffdfe223e180000001377efdfbd0c88bc922429e600000005dfbff7fe7f111f3343c908fa0c405bcc00000003bf6eeffd7e223e6491214f381a111f33381a111f33381a111f33381a111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,17),(2,35)] 0 20 30 0xc82629ea31310f34890a79a84843d58242de00b79244853c25422023f0c0000bfff9efeeffff6447e691214f36090b7a2e4857ccc0000df6bbc2ee3bd7e223e180001b5df2efd50000c487cd42421e6b9215f56090b7ab0485bcd22429eac1216f334890a79894453ccc0000dff93737efdd96223e8808a792e4857d58242de491214f3509087ab0485bd58242de6600002efdde9f27fef7111f456090b79a84843ccd22429e666600006ffcdfafe7fed3111f445189887ab0485bcd42421eac1216f24890a79a44853cc522429e6000067d55fb7f75ebf111f435688a7ab0485bd58242de491214f097898093cd42421eac1216f35090879a44853ccc82a229e00006f7d5f3b17f63f111f13c98878a84843cd58242deac1216f56090b7ab0485bc942421e691214f334890a7a044453c0000dbf98b7bef59fe223e279310f52098a7ab0485bd1542421eaa1210f56090b7ab0485bd58242deaa1210f34890a7980001a1f7767b9efbfc447d110d58242de180001affe6f7d5ffdfc89bcc942421e66000027fdd3bb77fefb111f424890a79244853c922429e491214f56090b79a44853cd22429e00006ffdcf3f37f6ff111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,17),(2,35)] 0 30 41 0xa41314f412098a79104c53d582021eac1216f333000033fcefdbfaef01888f9904c53d462621e4a1210f2509087ab14043c922429eaa1210f144909faa84843cc0000defbbe4bebed86223e8ac1216f40857cc82629ea31310f0843c300003f7e47efdafde1812784000074e8d3a7469d23022f35e8087ab0485bccc0000c4d1bf75efddc6223e68180001efe53fffdfcf0c89bd58242de491214f24890a79ae4857cd7242be491214f3000035feaeded3bf79888fa21ae4857c214f26090b79ae4857c214f4509087980001bfb23ebfdefbec447d0c82629ea31310f36090b79b3484fccd8242deaa1210f36090b79b0485bd122429e801213f000036eea7deb3bd7f888f9b44453d542421e6b9215f35c90afab0485bc25a2e023f25c90afab0485bcd7242be6891214f000037fe29dd7bdf6f888fa0400007f7dd9f7f6ff83126f36090b7ab0485bc300003eefe5ddfafbbf81279b0485bcd8242de6600006ffdd337f77e7f111f340843cd22429eac1216f24890a79244853c922429e8a1210f000037ece6dddbff7f888f9b14453c100003deeef3dd9f7a18127aae4857c922429e1ad17011f9b0485bcd8242de600006ffdce3ff57eff111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,17),(2,35)] 0 41 71 0x524989f8029e4b1014f000008110028000001900000be767e9fc0000c487d49a029ead1313f4c4a2000027fe6fdff20001890f8a84843d2a4000067d55fbff60003121f14890a7ab0485bd6a5880000cefabe7e2e0006243e279310f52c988f98842de2ab5013f000000008000000001900001a7f316ffde000c487cd482629e2a1210f22880a7ab0485bc00000000084000000640000697ddb9ff7c003121f410857c0000300408800000064000026fdd3bbf7e003121f266809f9244853d462621e0000100200400000032000037bee79fbbf801890fa2a84843c300002f99e7defbec01911f99104c53cc852027eac1216f000001000000009001900001b6577c7f5b600c487c3000001af6efdfbd601911798c15100001bf7776ffdeb00c487ccba229e10b7a8c4c43d462621e180001ffb13ffe17f80c093d542421ea41314f41080878600007dcfcfbbf5f603024f56090b7a8c4c43d542421e441314f40000000000c0100101900001a5b560715df00c487cc82629e641314f51898878a84843d542421eac1216f080000d7af1ebd6af406045e66000067a5dfbef7f603111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,17),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,17),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed17 : checkOwnerSeed 36 17 = true :=
  Free.cover_seed r36 (by decide) top17

set_option maxHeartbeats 0 in
abbrev top18 : Free.Cover 36 (Cert.seedSt 36 18) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,18),(2,35)] 0 0 22 0xc4fd5a2627eac5216f568909faaf4857ccc00013ff3befedffbde223e8ad1313f40c00013f51bacf567e06443eac5216f56290b79294843c200007f77ebbfd5feef810f98000277e72dfebff7fc447d154a421eac5216f24a90a7860000b76fd57f4edfeb226f56290b7ab1485bd00a427e660000dffb8f7ec5bdff111f13c9887ab1485bd5a2427e6ac5216f24a90a78400007dfbdefde77eff023f309487808fd58a42deac5216f402909f99a01484fc0000bcf7a8f38be3fe223e86ac5216f3402909f99800007fef3dbfaff3fc447c213f0853c94a421e6495214f402909f9254853d00a427e00001ffb5767ed7dff111f425e90afaaf4857c92a429e495214f25e90afa01484fd54a421eac5216f334a90a79800001fef30ffa3d7ec447d57a42be495214f402909fa01484fcd00a427e000007fbdf7faf6d7f111f34529087a01484fd00a427e805213f212808fa01484fd00a427e805213f5529087800000fee797ab6f3fc447ccd00a427e66000001fbdf77efddef111f45290879254853d00a427e6695214f0000007defbff7e6df888f9998000001ef7dffbfd7fc447c482629e495214f24a90a798000000ef7dffafe7fc447d54a421eaa5210f402909fa01484fc94a421e805213f0000000d6fbf777e7f888f9a01484fd12a429e0000000bdf7feffcff111f084fd00a427e687d211f00000001efbff7feaf888fa01484fc92a429e600000003df7feefdbf111f402909fa01484fcc00000003bebfdffbbe223e6687d211f000000006fbff7feb7888f999d0f088f991e4053d00a427e000000001f7fefddfb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,18),(2,35)] 0 22 32 0x22098a7a19b1485bcd4a421e805213f44a90a7800037eef35ffbbf7fc447d58a229e610afab4484fd5a2427ea31310f0c0000bbf7bd77dffa06241ead1213f3529087840000feefd67fabfddf021f26290b79a294843cd2a429e600009cc95e77efddcf111f432098a7840000efcb5e7be3df83121f34a90a7ab1485bcd2a429e6660000dff3df7baefd7b111f55e88a7ab4484fd5a2427ead1213f56290b79a94843d58a42de695214f341288a79800037fe55cd7bff6dc447d5a2627e10b7a2b4484fd58a42de495214f005bcd2a429e6a5210f3529087a01484fccd0fa423e0000d3fbdb1b8ebd7f111f368989fa2b1485bc210f34a90a7ab1485bd00a427e6600005fe3df6fefcdff111f44456290b79864c57d58a42de6a5210f34a90a784000001dedef6e797bf121f402909f8000367cd7dd7bf77fc447d5a2627ead1213f32098a79a54853c1000076edcbb566ddbb8117ab1485bd58a42de805213f334a90a7800037bee7def8fe3fc447d054a421e86ac5216f25290879254853c4500000003faffbd7fbee427e66600005fbbde6deffcf3111f30c0001ff77bbfddffe06443e1000030e1c3870a1c38c08bd58a42deaa5210f56290b7ab1485bd58a42de495214f402909f999a94843d00a427e0000dffb953e2bf17f111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,18),(2,35)] 0 32 44 0x88299310f568909fa8c4c43c98a42de10879344c4fd54a421ea31310f568989f9344c4fd462621ea31310f51898879800000800402000000c800001b029ccddf9806243ea5d114f56290b7ab4484fcd5a2627e82b0fc423e6ad1213f56290b7ab4484fc313f3084fc00000000040000100640000de6bd479cdf003121f4430843cc210f3300004ff9e7b7f7fe01888fa0427ea41314f0853c92a429e6ac5010f568909f9254853c213f00000ffdabb3f7bec1888f9904c53d097a42beabd215f41080879254853d54a421ead1213f5529087ab1485bcd12a429e0000d7f9cc3fe9f5c3111f45529087ab1485bd5a2427e109faa94843ccc0001bff5bef7dddac6223e886aa5210f0853d5a2427ead1213f0853c300007bb7afbf776ff99137ab4484fd5a2427e109f8427eaa5210f00006f7d8f2e52fe79888f920421e819315f36290b79254853c25422023f3300002ff9cebbf7fef5888fa22b4484fd5a2427e6495214f35e90af99800036fcf3dfebed7fc447d0cd8a42de6bd215f35e90af9860000001ed7f6effdff226f00006ffde3bff3beff888fa042de659311f5189887a064c57cd4a421e6a5210f35290879a94843c92a429e6a5210f35e90afaa94843cd00a427e60000d37a9b7a66fcfb111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,18),(2,35)] 0 44 71 0xc49a2627e6ac5216f0000000002004000019000017fef4ddd80000c487c313f084fc313f0c4fc52262de109fa000001000100180000c8000127f7b637100006243eaa5210f56290b7b5551000017f8f7dffb0000c487d5a2627ead1313f568989fab44c4fc00000c01000400000640000c9f35f7dee0003121f568989f842dead1313f568989f842de18a7800000001000020000c80001adf73ef7c60006243ead1300004cffef7ff60001911fa964c47c8aa029e4d1313f0c43c882629e2a5210f0c4fc000020a1000200000640000cb8b0e7eee8003121f30d61f8887d5a2627ea31310f56880879104c53c215f0857c213f00000000040000000190000377ee54fcaf000c487c313f568989fab44c4fc8a2029ea31013f00004f7cefbff7f001888fab1485bd5a2627e9d04400009d79cb7feff003121f51898879104c53d58a42dead1313f084fcc00004008010000000640000dfbb8f7ee5b803121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,18),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,18),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed18 : checkOwnerSeed 36 18 = true :=
  Free.cover_seed r36 (by decide) top18

set_option maxHeartbeats 0 in
abbrev top19 : Free.Cover 36 (Cert.seedSt 36 19) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 0 14 0xaa9210f40c000008a122c58a1606445e1000000ff77dff5def0c09bc20000030e0c3860a1c18117ab04857d012427e1000001e7f73ff1dfcfc087d552421e8c1215f56090afab04857d044c00000fff3f7fba7efe621e2a9210f080000000d1a3428d1a6045e6610a7800001cd079cb75e6cc447d082629e1800000fff3bff767ffc093c2581a024f212808f849c0c049e1000000b766ddb366edc08bd152421eaa9210f33000001fbef7b475ddb888faa4484fc2000000ffca7feb4fff8127aaa4843c2000000fdcf7fabeff781278400000176cddb974edf022f4549087a2a4843c200000002448902244981178000007df5bfc796ffc447c20000007beddfe3f7818137922d0d108f840000003e5cf9d3e7cf022f248808f90a22b10000000f717bc3da5ec087c000001efb5fbbfd7fe223e8180000018219af05100c883c452600000060866bc144d7220f08000000f7bdfbbeedfe047e10000001b77edb7f4dfc08fc48a02de8a9210f08000000091224088126045e1a405111f9004853cc000000cfadeebee6ce223ea91213f45490878429eaa9210f080000007ab5eb97a75e045e489014f0000001a6e7feefdff888fa2aa4843c20000000de7e7aefcf7812790b480000003f9dffbbbbfe049e100000003e7cf973e7cc08bc3480a223f080000001c3870a1c386045e6611300000000afffedfe4f913780000001f3aff7fa57c447cd102423e881211f416809f9204847d102423e180000000665f72fb97c887c0000000f9d7fbfd5be223e22605c029e899010f0800000000b805802606243e00000007deffddfb7f111f080000000418b122c50e045e61000000002244811224c08bc000000079dffbff77e223e819211f11100000000ef7fe5dfef988786000000004bf35f9adf221f00000000ed7feffdef888f9004853cc802429e891213f448909f8000000035bfc7fefbc447d002429e801214f20090a78029e210000000017f5f7affdc087cc00000000bded1f77ee223e809213f11111000000000dffae9bfd988798429e000000001effddf9fb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 14 20 0x111103000066bf25f9a7c001910f88a00003ffdb7fff36fc0cc43d59242deac9216f56090afab04857d59242de180003fe7f73ff1ffcfc087d58242beac9216f56090afab2485bcc20000002fedfec7dbfb89379a54453cd2a229e66664000015f44cb3ccf093111f414298b7a2b2485bc210f40c98afaaa4843d58242beac1215f5549087ab2485bd59242de1800013fff6bee5fffdc09bd59242deaa9210f56490b7ab2485bcccd22229e666600003e408ceed1a95b111f456490b788a80000fedf7ffd6efc0cc43c314f14c90a7ab2485bc300001fcbe73ded97ef813784b45c047eac1215f12e80b78600002edfdefed9bfff226f56490b79998229e608a7980000ef8d6a6b2a6e5c447d11522427e10878600001870c1c3850e03022f56490b7a02484fc98242be889014427e18000076ed5bb766ddbc08bd59242deaa9210f56490b7aaa4843cc20000000065702ab81d891f9999999800002b9c2bef47402c447d4b2623e831310f4140908fab04857d03262be10a7a02484fc200000112244881224589179304857c3000007f6ef7fef6dff8137aaa4843d552421eac1215f08000000370dba2dd36e243e60000083698dfd4f9ff111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 20 24 0x1110216f5549087a0421e619315f56490b7aaa4843d58242be1ad0d110f840001fcffde7ddf3fff023f56490b7aaa4843d59242deaa9210f3095048493cccccccc000115ce15f3a7a016223e8810afab2485bcc3262beac9216f24c90a7ab2485bc30000f1b1ce7b6363bd9137840001fdfddfbe9ff7f7024f56090af840001ffcfdff8dfff3f024f56490b78600003cdf97fed9bf6f026f333080000001c3870a1c386045e608a7980002ef8d6a6b2a6e5c447c522427e88aa9210f40843c3000066daaff48dbd019137aaa4843d58242beac1215f5549087ab2485bd59242de1800042bc9017930af2c893d59242deaa9210f5549087ab2485bd59242de6610000000fe3ff57faffc487ccccc00027c8119dca352b6223e8ad9314f44411400007effeeffcfc0019887860000cf87dded9f1f03126f56490b7aaa4843d18242be4c1215f56490b7840001f7bfdef79fdeff024f56090afab2485bd58242beac9216f56490b79820000007e5bbf8f77fb024f0c000000270e9d3a74ee245e100000005f3f7e7df3fc48bccccc46a22de000015f44cb38cf093111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 24 27 0xab5114f31628a310f14c90a7a1aa4843d59242de831310f040003fbedbfdfb7da0604deac9216f26090af820001f977dcabde5dff023f096878493c25a1e124f0c0002d7eb2bd535fade447e180003fdff6fbf3ffbfc887d552421e61000000bb75dbe6cf76c487ccd552421e666600009ac7d2e68e12b3111f4456c98a7ab04857d1552421e295316f4189887a060000e9f3ddd3d7fb03120f0c00027eb3b58facfd06443e180003ffa877d77f518c49bd58242be1000070e1c385061c38c08bd59242deac9216f080000f7a7bd2da9ef4e043eaa9210f56090afaaa4843d58242beac9216f0c00003f6dbb6f9b7ede243e666aa9210f080000002dbb6f9b7ade243e66610a7800003c1051c171c68c447d0216f45549087ab04857d0502423eac1215f0c0003ff2dbfe5bffc06049e100007fffb67ef7ff78c09bd59242deaa9210f0c00039f7fb7f73efffe44de1000064c99326449932c08bc30000fefdef7cefbf7f811faaa4843d59242deaa9210f56490b78600001f37df9bddcdff123f3080000006fb6b5bed7be049e66660001a03618cbd0f8f3111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 27 31 0x148909fa2042de8ac5114f40c98afaaa4843c214f55490879304857d59242deaa9210f56490b7ab04857d59242deac1215f56090af9b2485bc200000ce9e74f2a79d3890faaa4843cd8242be18000000fb79ec7de7fc89bccc000207e921aa28f6ee223e2a9210f524989f8a64853d582229e81ad41110f86000135e0866bc14c03220f56490b7aaa4843c30000f3bfebbbe77fff9137860001fdfbde7ddf7eff023f5549087ab2485bc20000ffb6ef9b6fedbf811fab2485bc20000cfffef3f8fffff8137ab2485bd58242be6a9210f3554908784000000048912044893022f08000000099eccb666b6243e66601214f3300004f33c313259981888fa2af4453d11062621e819315f56090afab2485bd58242be100003afdd6eeb775fbc487c20000fe7fef1fef9fff811f84bc4c249eaa9210f56090af9b04857d58242be6610000000ef7e6f7fcffc49bcccc0003536f047aaec4be223e88ac9216f335c22114f56490b7ab2485bc20000e7ffebcfefdf9f890782000177ffcedfdddfff024f554908784b844249e1000055eaa75562abd5c487d59242deaa9210f3549087998229e66600013f71d69f16497b111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 31 34 0x8a49313f14c90a7a06ad1424de81800057f9f0ff375fc0c093d552421e10a7ab2485bd59242deaa9210f0c0003ff3fa9ff8ffe7e043eac9216f56090afab2485bd58242beac1215f56490b7869014447eaa9210f56090af868034443e66000103f490d5147b77111f4436c98a7a060001fcff5bfbdee003120f34c90a7a0c4c43d0300005ffbecbfeff9018907ab04857d58242be1ad0d110f8600004c991264c99327022f080003fbfbb77f3fefee049eac9216f5549087ab2485bd59242deaa9210f36490b7ab2485bd58242be1a405111f840000000e183850e1c3022f33080000000387ffabe78e24de00002e44ca8989eb1f111f568989f8a4484fd0114f441898879a64853c210f40c98afab04857d58242be1000057ff627fe55ffdc093c30000bbdbee7b67b7fd813784b45c047eac9216f5549087ab2485bd59242deaa9210f36490b7ab2485bcd8242be1a405111f84000000048912044893022f330c0000000332fb97dcbe443e00002e44cc8989eb1f111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 34 39 0x9147a221e210af822be08af9354053c43262de2243d110f56880a7860000017e5bfbdfdee3222f0857c420000000d6fbfe7fef1810f88984057c40000804011010080064000127c8132e4f9023027f2524989f8a64853d0d52421e6c9216f4189887860001fef61fded7fb03024f36490b7ab04857d03202de6c9216f24c90a78400005fff5ffc9ffff3026f0c00019fde3ffb3fbee604de180001fffc7fff3fff8c88fd552421e61a405111f99aaa4843ccc0001358ea5cd1c2566223e469d316f56490b786000135e0866bc14c03220f56490b7ab2485bc932429e100007773a39dd4eee6c087c932429e6c9216f24c90a784000193260c991264cb022f56490b7a02484fd152421e661000000012244811224c08bccc00027ee32d3e2c92f6223e69d316f454c90a7a0c4c43d030000fe3be1ff8ffc01890faaa4843cd9242deaa9210f080003fbf79dfbbefdfe047eaa9210f5549087aaa4843d552421e6c9216f5549087999984000000048912044893022f0c000000078f3fbfff5e44de660001af830eee901b97111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 39 45 0x54b2625e2a5d014f52a88879094043c48aa221e2a31310f25a80af8a904c57c462621e259312f00004000a504804001900005aae2400b55c00c09fd1030000e6af25f9afc001910fa8c4c43d58242be499214f5189887ab2485bd062621ea31310f524989f9a8c4c43c0003100604800010064000015d44cb3ccf003121f56c98a78a14c5bd59242deac1215f56090af8421e10878421e1087a924c4fd062621e60000408c5100004603200009f20467768d401890fa1b4c5bd492627e8ac9216f56490b7aa64853d04a021e180001eb1203d665040c083c51202de499214f24c90a7860001eed7defeddbf03226f56490b7aa4484fcccc54e0c8c43c000177c6b535953606223e88810b7a954453d0210f40c98afab2485bc9aa427e4c1215f2128087a064c57d59242deaa9210f56490b7aaa4843cd122427e66600008ae30afbd3d003111f36490b7a20c4c43d062621eac9216f5549087a064c57d59242de4d5213f26090afa08405bd4560a804fcd8242beac9216f56090afa24484fccd552421e6600013d1196df5d4183111f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 45 52 0x295316f516c9a314f14c90a7a9a404fc8b2029e2a440000d7ffdeffd80003014f14c90a7a904c53c000008201022800006400009ac7d2e68c0003121f56c98a78aa4843c3000076ddebf7ef000191178021e18b79124053c016f1085bd58242be810b7ab04857d482629e0001602901808000032000007820a382e0001890fab2485bd58242be281211f54c90a79144053d59242de4c1215f1549087ab2485bcd5a62de2a9210f0000300402c00800019000041cd528d734000c487c216f40843c215f40857c0002c010aa00080006400008ae70afbd38003121f0857d59242de499214f093948093d030000f66fef7f6ec001913799800050030148050000c8000173c6b535950006243e291213f455490878421ea31310f4189887a96404fc932429eac9216f56490b7a8c4c43d59242deaa9210f52098a7ab2485bcc000000420000080006400013e408ceed1a003121f456c98a78a64853d030000e6bf25f9afc001910f860001f727997dcbe003221f52a809f8a04847d05a021e1800072c5c397265c00c08bc502423e831310f140908fa924c4fcc0001000404800000064000015744cb3ccf003121f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,19),(2,35)] 0 52 71 0x189f8629e18a78629e18a78b04857d5a2627e18a7802de18a7ab44c4fc532429e000000809818000003200004329a361c00001890f8a4484fd58a027ead9314f000023242cc1000001900004a6de09f540000c487c9b2629e2b50c400013f71d69f100003121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,19),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,19),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed19 : checkOwnerSeed 36 19 = true :=
  Free.cover_seed r36 (by decide) top19

set_option maxHeartbeats 0 in
abbrev top20 : Free.Cover 36 (Cert.seedSt 36 20) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,20),(2,35)] 0 0 23 0xa74853c55a421e888acd216f30853d55a421eaad210f30400000054a950254a96045e6600023b4dddf6bf76df111f56c98a7aa74853c98a42beacd216f56690b7aab4843d55a421e6aad210f0001bff7e8df9bbbff888fa2b3485bd155a421eaad210f56690b7aab4843d55a421e1a507111f9980005f7bb71f65fd7fc447d5a2627e8831310f4568989fa03484fc98a42beacd216f3300001fa7aeffd5fbfb888fa2904c53d1462621eacd216f0853d55a421eacd216f55690878400007fdfddffb7bfbb026f080000af5ebd7a65ebd6045e6666000067650cffb7f71f111f451898878400003effdd67b9fffb026f56690b79aab4843ccc00007f5fbbff372bfe223e8aad210f3300000ff7ceffdefbff888f9aab4843c3000007bfe69b9f7fef9137aab4843d55a421eaad210f0d283888fcc00001fdfabda3deffe223e666000007efddffbf77ff111f4355690878429e000003efddffbfb7f7111f5569087840000000210000a000b124f33000000f7ceffdfebff888f99840000003fdda7bfa4ff024f30290a78000003bf77feff9fec447ccd55a421eaad210f0800000070a1c3070e1e045e0000006fddfe3fb7ff111f3080000005fb1fb7e377e049eaad210f00000017eeffdff9ff888f99840000000fdeadbfd5bf024f00000007eeffdffaff888f9a22507109f9f13088f98600000007ddffbb777b226f3e26111f3005bcc00000007bbff7faf7e223e667c4c223e88941c427e805214f3000000006e7fdffbf7888f984000000005cf9b3e7c7022f3e26111f333e26111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,20),(2,35)] 0 23 33 0x111099a42deaad210f55690878a08000001ff4ffefe9ffcc43cc0006dfdf13ff7fedfe223ead9314f5569087ab3485bd59a42de688941c427e600037febddfbbfd3ff111f0c53cd158a229eacd216f0c0007fddfadff7ff806443e69d214f56690b7ab3485bd58a42beaad210f33000123f5e67fdefbf9888fa2b04453cd55a421e6ac5215f56690b7ab3485bd59a42de180000017d49ee5f72fc887ccc0006fbd7baf26fa7fe223e8a31310f56690b7ab14857d59a42de6666695213f30001bff7eedbddf94b888fab64c53c53a429e18000bbfbd5f7eeff80c88fc20000a7e52e29d94fcb890f840003fdbfdedfbf6fff023f56290af9999980005ffbf737ef7dc5c447d1062621ea31310f426290afab3485bd55a421eacd216f55690879874453cc0006fd9fa3d73feff6223e289310f445569087aab4843d030000ca0749901eb3019107ab3485bc2000193264c991264c981178600035ffddcf6bffbff226f333300019b874efbdf5aff888fab64c53d159a42de831310f45569087aab4843d55a421eaad210f56690b7ab3485bd59a42de100001f6fb7fecd7ffdc483d55a421e10000003ff2b6ef56ffc093ccc000699d7bae627aff6223e6acd216f56690b7ab3485bd59a42de66600037fef15fdbdf7ff111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,20),(2,35)] 0 33 45 0x2b3485bd062621eacd216f24e90a7aab4843c30000f70fa97dcbec01910f800020040080020200c80006fb5db8fb2fe006243e1087a984453c210f56290af8421eac5215f30000a0000000020001900000fd3d77feefd00c487d114ba229eacd216f0853d462621e1af1b011f9800000203400000000c80006ceca19ff7fec06243e88a31310f13680b7ab3485bd58a42be6aad210f330001bfd3eeffcdca81888f9aa74853d59a42deacd216f55690879998000dffaf77f2fe5e0c447cd0214f0853d55a421e18000e7df734dcfbff0c89bd59a42de10a78429eaad210f0853ccc0006fbdb8ada3fcf86223e888666600033feeddffbff3c3111f2244432488a7a0c4c43d0d9a42de4c5215f406909faab4843c0000e69ebbef7befe6223e6d9314f14498b7860003dbfe9dffb7fd7b226f36690b7ab14857cccc0006ffdf3bff67e3f6223e6acd216f0c5bcd8a42be6acd216f36690b7aab4843d55a421e10000000e103860e1c3c08bcd55a421e600037befc97c3f97fb111f440db25888fd098a42be10000f1fbf43f6fc7efc093d03a423e600027f6fc5ffbff77f111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,20),(2,35)] 0 45 71 0x568989f9364c53c9b2629e4d1313f00004a090100000001900005ad9737de00000c487d5a2627ea5d013f0c53c314f0c53c000100200400000006400027debddf9200003121f080006ffdfbbef600006243ead9314f14e90a79174053c892627e000000000120000003200009ff7ee6fdc0001890fa0a0ab4843c000100600c00000006400035ecfd1fb9c0003121f341569087860003efe7dffcbe0003024f560809faad404fc55a421e00000000000010000320001b757eed7d70001890fab64c53c215f40857d55a421eacd216f0c0000afffaffb6e000644de10af800008810022080000c8000689d7baee260006243e6acd216f300000000640001000190000defbc57fef6000c487c53a429e2ad210f456690b798029ead9010f3000020400004000001900008e53777defd000c487d5b2629e285211f1142908fab3485bc016f142908f98000dfbbf46fedd800c447d5b2629ea69114f4456690b7860003c667dbef8de003226f41898878429e18000ffdbd7ff6bfc00c093d55a421e1ae43110f86c074047e42d013f0d7218887d0cc0000104008400000064000136050993bf3003121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,20),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,20),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed20 : checkOwnerSeed 36 20 = true :=
  Free.cover_seed r36 (by decide) top20

set_option maxHeartbeats 0 in
abbrev top21 : Free.Cover 36 (Cert.seedSt 36 21) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,21),(2,35)] 0 0 24 0x314f45589087ab4485bd562421ead1216f080009f3e78f9a3e7cfe045ead1216f56890b7860001afefd7fd5fdfef226f095048493ccc000df7abb7b0bb5ffe223e18a7a2b64c53d1582623ead1216f5589087a0c4c43d5a242deab1210f56890b7999800189b2f6fb9fbbfbc447cc542429e8aa1214f56890b79998000bd77f6ffcffbebc447d1062621ea31310f425090a7aac4843cd5a242dead1216f55890879980003f5796ff937b7fc447d10d5a242de6ad1216f5589087ab4485bd562421eab1210f55890879a54453cc0001f6bbb7a25fdebe223ea31310f56890b7aac4843d562421e691114f33300003fefccffbbf6dd888faa84853d0314f26490afab24857ccc000077afb7fee7cffe223e8ab1210f3300000fe7edffbef7ff888f98400000e3b51db0edc77021f3000007efedffbf77ff888faac4843d562421eab1210f12898000017ff7f7ce5fffc89bcccc12429e000007dddbff7d6bdf111f334589087aac4843c000007bfb7fefd5ffe223e249313f08000000a102840a142e045e6000001dfdbff7fcfff111f345890878a6484fd162421e00b780000032f6efdffbffc447ccd562421e180000017b5fbdef9efc88fc000000bfb7febfcffe223e86100000008c6c61630b1c087cc0000003fb7febfd7fe223e899213f080000003db75ebeebf6049e2820000001fdfaf7fd5ff013f30000000beddfbff6ff888f99a015088f99a015088fa26484fcd00a8447cc200000000cdbeadf76f810fa015088f8400000000daff5fffe7026f3402a111f33402a111f33402a111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,21),(2,35)] 0 24 34 0x44144908fa2b4485bd5a242dead1216f5589087aac4843d562421e889824427eab1210f3558908798001bd7774b713ebfdc447cd15a242de18001ff77f2ffdffe00c887cd42429ead1216f08000bfbff377eefeffe049e6c9215f3558908798001b3f5b6efdef3fec447cda2627e8864c9215f356890b7ab4485bccccc0004ffbf31fafbc7fe223e2a1310f456890b7ab4485bd59242beac9215f55890879998001bbf7b62fdfdbfbc447d1020003eafbed1f3fabef8127ab4485bd5a242de666660006ffdfdb7b5f2f5f111f56c98a7a2af4453d57a229e6ab1210f56890b7ab24857d5a242de6d1216f56890b7aac4843ccc4a229e18000000033edddfee6c88fc0005b7bfb4387bdfbe223e818a7ab64c53d492627eaa1214f56890b7860007ff53dfca7ffc03024f55090a7860007fdf7cfdf7ffb03221f0853c20003fffbecefbff7f98137ab4485bccc00086d87b73effddfe223e8ab1210f455890878429ead1216f3558908784000003ed5f6b7b1fdb121f33300037de9ccf7bfd6fd888fa0629e81b74d111f9b24857cd9242be660004afdfdbf77f6fff111f0d7a28887d1562421e18000ca0f50941eb328c883d5a242de6660006fbdfdb7b7feedf111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,21),(2,35)] 0 34 46 0x1aa84853d542429ead1216f300000100000000000190001bd57f6ffdff800c487d1062621ea31310f0843d5a242de1087800040084100040400c80005fa3cb7fcdbd006243e18a7a2b4485bcd5a242dead1216f5589087aac4843d562421e00000080000a000003200037daeede897f601890fa28c4c43d5a242dea31310f54c909f9800000000080000000c8000dff9f33feffd806243e88819315f55890879a284853cc000dffafb77eff4e06223e81887a0229e6831310f33300023ee5edffbfe7c1888fa2228c4c43d02202de6d1216f333300033fceed7fbcb7e1888f8629eab1210f5589087aac4843c942429e6d1216f36890b79b4485bcda242de18000061f36fddc3e78c49bccccc000dffb9b1f2bad786223e881887a0429e6d1216f35589087a2c4843cd562421e60006cfda59ff7ecfb3111f4436e88a79b74453d5a242de8831310f30853c942429eab1210f55890879b4485bccc30000007e8fffb7f57d913780001f8686fddf3bfec447d5a2627e88ab1210f55890879b4485bcda242deab1210f0c000001bd8fdef7cf7e447e0006fd5fcb7f1fefff111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,21),(2,35)] 0 46 71 0x1364c53c55a2627e000100220c00000003200017f6ee1fb800001890fab44c4fd5a2627ead1313f000080108200000001900013bf7b66fd00000c487d0c240006ffdfdbfb400003121f56c98a78ac4843d5b2629eabd013f14e98b7ab64c53d5a242de000100200420400003200012defed2e180001890f8629e10b78ac4843c216f534809f9364c53d492627e10b7ab64c53c216f000100000000000001900010db0f6efde0000c487c215f15890879174053d5a242de0001402805001000032000345e3ed77b60001890f8629e10af842be10af800080000000000000c800095fbfb7fefc0006243e1af45110faac4843d5ba021eab9013f00000200000000000190001bcf7f6dfdfc000c487c314f52c988fa964053c316f52c988fab4485bc30000e8192d432780019127800000008000408000c8000df7abb7b4bb0006243e18a7a2b64c53d0512423ead1216f5589087a0c4c43d5a242de289211f3000000000008000001900018932f6fbdfb000c487c300017f4fea7f900001890f8600037edfdff67fa003026f5589087a0c4c43c8988f804fc36e9a223f518809faac4843c36e9a223f4189887ab44c4fcc00000d00802600800640006f8559a482f2003121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,21),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,21),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed21 : checkOwnerSeed 36 21 = true :=
  Free.cover_seed r36 (by decide) top21

set_option maxHeartbeats 0 in
abbrev top22 : Free.Cover 36 (Cert.seedSt 36 22) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,22),(2,35)] 0 0 23 0x2b64c53d0c99a42be666660004ffbf57fe7fcf7b111f11569a310f55a9087ab5485bd56a421ead5216f3412908f99834853c0003ff5fafdd7e9ff6223e8a9d213f54e909fa220c4c43d56a421eab5210f56a90b7ab5485bd5aa42deab5210f0d385888fccd02a427e000133afd5dc4f5feb111f141111080001fd7fabfd1ffafe245e8a5110f30288a7800000004000000080c8000044c4260489884e20000c58ccca88b199b037f15290a7a904c53c34e16223f33000037dfebff7beffd888fa8c4c43cd59a42be6689d213f30453c00007f7fafbdf7bcb6223e86ab5210f55a90879800007eff5ffb777fec447cc30000078289af05335f9107aad4843d56a421eab5210f13080b799800003eff5ed1fb7fec447cd56a421e889c2c427e625211f000003dfebff7faffd888fa1a094847cd04a423e60000033dd7feff9ffb111f340a909f9998000006f75ffbff7f6c447d54a429e625211f3330000005f6bff7fe7fd888f99860000007f9cfeff777b226f330000001febff7fabfd888f9aaa4c0000005fbeddffb7fe44de60000003fd7feffdbfb111f33412908f980000007f5ffbff73ec447d04a423e660000000fd7feffdefb111f3412908f980000001f5ffbff7dec447cc4c2200000003cfda3f7ebf022f3680b79034853ccc00000007affcbfbf76223e66600000001d7feffdfdb111f3412908f98000000035ffbff7fac447cccc00000000affdffbfe6223e80d214f3422e111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,22),(2,35)] 0 23 33 0x22220c4c43d56a421eacd215f55a9087ab5485bccc001bef37a77d7fbff6223e86ac1311f35290a79334857c2000357ff6aff6d5ffd8127a094847ccc0013fb7f2bfdffbbf6223ead9314f0847d062621e6ad5216f55a9087ab5485bd56a421e825211f330006fd9fe3773feff5888fa2b5485bd462621eab5210f55a9087ab5485bd56a421eab5210f55548087880007ff7fdb5e5ffeff020f20043c000bffffb6bcff6ffe821ed0dc02de1a70b111f99980037deef45d97f5fec447d111054262de88231310f55a9087ab5485bd56a421eacd215f412908f8429e660001cd3f579ef7dfd3111f568989fa22b5485bd56a421e8ad5216f55a9087aad4843cccc001b5b2f2fbdffbbf6223e88ad5216f56a90b7999980037fef35fbbdf7fec447d5a2627e831310f14a98b7840007bfffd7e67fffef026f56a90b7ab34857ccd6a421e6666000dfebfd7f66e57f3111f356690afab5485bc99a42be6ad5216f56a90b7aad4843c25616124f355a90879980037beff17c3f97fac447d054a429e08003fe6ff7ff3cde00c09bd56a421e10003e9bf45fa2fd37ec087c200076d7fedae7db5ff8127ab5485bd59a42be6666660005ffbf537cf7dc5b111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,22),(2,35)] 0 33 44 0x15a2627e88ad5216f55a90878429e4a5214f0c001cf9b3a7cd9f3806045e600000003040000000320006ceca49ff7fee01890fa042deac1211f4189887a8c4c43d53a427e600040000000000420320004b7d7ebff5fce01890fa28c4c43d5aa42de10a7ab5485bccccc001bff6fafbddf9406223ea55114f55290a79b5485bcdaa42de4a5214f55a90879aad4843c001bff778dfdbbbf06223e6a51114f570909f9b5485bc30007dbfeeb7f7f6fe181279b5485bd56a421eab5210f55a90879294853ccc001bef7b2b68ff3f86223e86d9314f455a9087aad4843d11385884fcc001b7f7d2ffdffb7c6223e6d9314f440c001ebfbc9ffd7f7f8644deab5210f36a90b799980017fef95bfbfb7ecc447cdba229e6c1211f0453d0daa42de10879b34857d56a421e6cd215f36a90b79980003f4f65ffbbf7f6c447d5a2627e868ad5216f356690afab5485bd5aa42dead5216f0c00000fff19fdfefef644de666000df7af47e4df4ffb111f440c53d1110214f55a908799aa4c000003dfaeddffbffe44de6660008ed37d7defddb7b111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,22),(2,35)] 0 44 71 0x2b64c53cba40005ffbed7fc000003121f326c98a7ab2404fc00000400800000000640009fdbf97fe800003121f15a90879548001bf67f8fdc800006243e18a78ab5485bd582623e2261400027dfbe7ed1000018117a93718b7ab44c4fc0004008010100000064000cf7bbd1f6400003121f4160908f8ad4843c000c45811000000006400014d3f57def00003121f0c4fc56a421ea49313f524989f800004060120020000c8001b5b4fa6fde00006243e10afa648001bbf79affde80006243e2a5214f4560908f910404fc0000000000012000064000deebfd7fe6e0003121f356690afab5485bd582623e64a5214f56a90b7a2b04c47d182423e000de7bfc5f0fe0003111f40847c844001ef37fbffdf7000662de108f8423e108f800000000120000000c8000bf77ea6fdef0006243e6d5316f085bd56a421e18003ef6fb76f9fd000c09bc30007def7ebfe7f60018127a0c4c43d5c2021ead9010f56690afa0c4c43d462621e60000482004801000032000692c7e0b277c001890fab64c53cc94a429e66000100000000000003200067f5fabff7fe001890fab44c4fc210f0843d582423e6108f9800000040000000000c8001bfe5fafddfe8006243e8ad5216f360988fa0c4c43d062621ead5216f56a90b7ab5485bc55260001af05135e0a6003220f55a9087aa7484fc0004080010000040064000d33afd5dc4f5803121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,22),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,22),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed22 : checkOwnerSeed 36 22 = true :=
  Free.cover_seed r36 (by decide) top22

set_option maxHeartbeats 0 in
abbrev top23 : Free.Cover 36 (Cert.seedSt 36 23) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,23),(2,35)] 0 0 21 0x60002ff7e9fedbff003226f56c90b79334c00073ef99c7a7df3fe24de1ae011107ab44857cccccc0a229e0003ff7dcff99f9fb3111f44455c9087936485bd5b242dead1215f56890af99804843c0003b6de9e7bbf7fee223ead1313f55c9087aae4843c300007bffc7fef7f7ff910f86a034447e100003fddb7fb32ff76c093d5a242be6695114f30c909f80003fd5f3f739eff5c447d542427e4d1215f0c0000ffbf9dbbef7ffe44de10000007713b85dc6eec487ccc0000fefe9ffbef6fee223eab9210f0c00003febbffb77d78644de88a034427e1000004418220401060c08fc35c02220f330843c00007efb9bfaf77fe6223eaa1213f33344488a7a004843c00001eff9ffbfb7bee223e661800001f7f7b77f8fffc89bccc00001eff9ffbfc7fee223e881a80d111f999844853c000006fb9ffbfe7fee223e66aad3000001efef6eff9fff91379844853c000006ff9ffbfe7fee223e291211f330d7008883d002421e801210f0000003fe7feffcfbb888f9a244847d002421e6819213f0000003fe7f6ffd7fb888f9860000007bd7fdfcf7ff226f330000003fe3feffdbfb888fa004843c3501a223f12498000000ff7df3bfcffc89bd032427e0000003fcffdffb3f7111f3080000003fb7e3f6f8fe049e100000004a152254a15c08bc422429e1a415110f80000007f3ff7fcf75c447d142427e66801210f300000006e7feffde7b888fa044853ccc0000000f9ffbff7eee223e819213f0853cc000000079ffbff7f6e223e66600000001cffdffbfd7111f40890a79a044853c000000019ffbff7fce223e6801210f005bc210f0000000027fefbdff9888f98421e411214f0c000000003dfbf7efc6445e000000000bfdffbff3111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,23),(2,35)] 0 21 31 0xd8a229e6ae9310f55c908786c45c249e100035eff639f6d7bfdc093d5b242de666660013f57fcefddcbfb7111f57498878ae4843d15b2629e864d9216f55c908786b804441e10000003264c913264cc08bcc00307efc9efbff7fee223e2a1213f15490a786001ff77f9fbdffe003221f55490a7aae4843c3000f7fffa4deffff7991379b44857d5b242de66819213f30009ffbbc79ebf9feb888fab44c4fd5d2621eab9210f55c9087aae4843c3000f7fffa4eeffff799137ab44857d5a242bead1215f33330890a78006dfd7d3e73becfdc447d15b242de8aa9214f455c90879344857cdb242de12d0f0927984000003bdddecef377b121f3330843c0037d8bf9f9bed1fe6223e88291211f56c90b7a136485bd5a242be1ae011107ab44857d5b242de10000005fb2fd57eebfc487c20000000025faafdd7b890f8002fd9fe27d3feffdc447d5b2629e686ad1215f333000dffb7e7f8ffdff9888f88ae551887a22b04c47c890001dfedfbff9f7e006629ead9216f26890af84000fff7f4f7cfefe9f026f56c90b7ab44857ccccc00147ef68ff9de77ee223e6ab9210f0c000be6d5b3eaf9e006447ead9216f56c90b7ab44857d5b242dead1215f56c90b7ab6485bd5b242de1000000cff7df1fefbfc483d002421e60003fd7f8d487fbdf7111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,23),(2,35)] 0 31 41 0x109f9954453d0d52429e6e5213f36c90b7992a4853d032427e68a9214f0009f6bdc6fedfdec1888f8ae4843c572421e6a9214f36890af9b44857cdb242deab9210f36890afa2e4843ccc0007fee19ffbfe7f06223e886d9216f0843d020000a4852428214901890faae4843cdb242deab9210f36c90b7aae4843c0017ecfd98ebff7fc6223e08a7a1b6485bc9a242be66d9216f331369000001fed6c75bddbcc49bd572421e666001bdf7e4fbdee37a3111f44362908fa1aae4843cdb242de6d9216f355c9087998002ff9fe37c7f6fdcc447d1492627e818007bf9ef1ff7f3dffc89bcdb242de66666001bbf7fc7bdffbcb7111f457498879aa4853d572421e6a1316f36c90b7ab6485bc200001a3468d0a3468d81179984000003f715fce7bfdf024f080000007eaabbdf57fe049e801210f0009fcbfe2fef4ddfb888fa22ba4c43c572421e08a7a0429e4d1215f36890af9b44857cda242be61800001efd6bf7eddfbc88bc20000002840a042850b8117998844853c3482a221f00086fb765dedd99eb888fab24453d572421e6b9210f55c9087840007bf3dd9edcf7e43121f36c90b79b6485bcdb242dead9216f56c90b7ab44857ccd002421e6001bfd75c9ec9fadf7111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,23),(2,35)] 0 41 50 0x36c98a7998a44847c0000002000000000064001bf76fcff5ff0003121f33a88a799d4453ccea229ea59311f56c90b78421e18007f65c77df6ce000c49bc9ca427e00b7ab94043d5ba021ea59311f56c90b79ba4c43d5b242de8a59311f524989f9800004008080120000c80013c0f31390290006243e18006ff5bf57f600000c49bc314f55c908790a0007bf5bf7ff7ef000cc53d48a021e839010f22a808f9b6485bd5a242be660000800000000000032000d1ebda3fef78001890f8421e6108786c524443e10879b6485bc210f0843c210f0843c0000000004220000064000bfc7f8d48ffa003121f36c90b78ae4843d5b242de0004000010000060032000dffbee7fcefc801890fa2ba4c43d572421e4a9214f55c9087800108200420001000c80027b65e9e7bff7006243e661114f33088a7aba4c43ccc2229e66ab9210f418988799800000000200000000c80034bebf8f7b777806243e6180034689123468d000c88bc214f53a80b78429e6ab9210f3300008000800000000190006bfdb91ff7bec80c487cdd2621e6d9216f455c9087a06001edff5dffdbfeb03226f55c90879b6485bc2603a023f40c98afab6485bcdb242de666001be755c9fd1e9f03111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,23),(2,35)] 0 50 71 0xc43c310f236809f8029e1887800000000040000000c80017fe7b9df8000006243eae9310f15490a7ab44c4fc214f26e809f8b44857c00080100200000000640010df6ecfbd000003121f13c809f8ae4843c9d2621e2a9214f568989fab44c4fc0000000408000000064001bfd75cbec800003121f43568989f9364c53d5d2621e4cd013f0008fabfe7fee00001888faba4c43c216f0c53cc9c2029eae9310f000020008000000001900060fdf93ff780000c487d572421eae9310f538809fab94043d5d2621ead1215f000dafbfe7baf80001888f8627eae9310f23480a7a9a404fc9aa029e10afa000000002000400000c800367ebe9f79d00006243ead9216f15490a7aae4843cdb242deaa9214f00020140080000000190006f317f3f77d0000c487c4fa229ead1313f57498878aa4853d572421e4a9214f55c9087aba4c43c0000000004020000064000be67f89fcfe0003121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,23),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,23),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed23 : checkOwnerSeed 36 23 = true :=
  Free.cover_seed r36 (by decide) top23

set_option maxHeartbeats 0 in
abbrev top24 : Free.Cover 36 (Cert.seedSt 36 24) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,24),(2,35)] 0 0 23 0x15a2627e818a7aa9484fc57a421e8831310f55e9087ab54857c20007fefdefdd3ffbf78127a354857d5aa42be1af0311079a2290f109f99800137abb7a62fcfbbc447d157a421ead5215f0800068d1a3460d1a346045eadd216f56e90b7ab54857cc20000027ee3f59fbcfd890f99904c53c000bfdf61ff4fafdde223eadd216f43302908798000ff9ff7feefdefbc447d097a421e1a90f111f986a43c447e1a90f111f9814843c0003fdfbbfb7aeefde223e8ad1313f56a90af8400003ffc97fb86fff3024f3080000017f1bf2dfd6fe243e695114f00003f7fe7fdf3b7f7888f9aaf4843c2000018dec6f433b1bd810f84000052a54a912254ab022f0d487888fcc3a427e00007eff1efbf77fef111f30d7818883cc2000000ffe69dfcd3ff8127980000fbff7fefe8ffbc447cc20000014a852854a953811798421e00001effdffbfd7fe7111f30c00001fd73ff6fdaff644de6600000eff9ffbfe7fef111f445e90879800001bfb7feffdffbc447d024a0e023f344a908f9800000bff7feefc7fbc447ccd12a423e000000ffdffbff5fef111f330843c000001ffbff7fedfce223e00a7a014843d00a421e0000007fdffbfb77ef111f3029087840000002f5fa9eff1bf024f30000001feffdffb9f7888fa29484fd106a62be945c423e8a5213f452909fa014843cc0000003f3f57fe7bde223e681d213f1a0a111f40e909f9a07484fc0000000fbff7eefede223e10000000075baeddf6ec087cc6828447c42a429e415214f40a90a78000000077fef7dff3c447cd122021e895211f000000002ffdffaff7888f8029e66000000005ffbbf7fe7111f416908f89054853d05a423e6000000001dfbff7bcb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,24),(2,35)] 0 23 33 0x111157a421e1800f6ffae6fedff5fec89bcdaa42be6dd216f44131000000bfe5dd7fefff8087800ffbffd6eefff7ffc847c3000fdfbf6cf5fbf7ef9117ab7485bd5aa42be88a43c427e1800000fff6be77efffc89bcc006f7ddf2652fe7fde223e6220036fdbfddfb000003110f35690a7a1b54857d5ba42de6dd216f56e90b799a07484fc006ffdd7bb72deffde223e8681087aab4853c3521e223f33340e909f8005fe3ff7befcdfdbc447c3001affefe7b58000019137aba4c43d57a421e1a90f111f9014843d02a429e615214f001bef7fefbdffbb77888fab44c4fc54a427e2bd210f56e90b78429eabd210f56e90b7ab7485bc200007df3ef9d6cfbe7890f84000003e7df3af977cf121f14161e213f30a90a78001ffb7766ef7dff3c447d03001ff77fafedffe001910f86001fbf6edddbf7ee03222f55e9087aaf4843d5ba42dead5215f56e90b79984000007ffde9bff7d3f120f44a908f9800dffbb53f2bf17fbc447cd5aa42be8ad5215f080003ffea3fd54fffae049e66660037fcffdeebbf5eef111f5749887a218f4c5bd57a421e1000fefffe77cdfffdec09bccc0a421e81d213f33000bfe7faef9ffbde5888fab44c4fd5aa42be10afab7485bc57a421eadd216f0800058b162c50b162c6045e180001feff76e7ddffec89bc2000001cb872c5cb9738917a07484fd422229e00167cdfdf79f77fcf111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,24),(2,35)] 0 33 45 0x18879842be8add216f0c007fdf7eaff7ffb006443e66849313f00002400804010000190009cd8fb5def5dc00c487d0214f15e90878429e610a7800000000400000000c8006efdbf9ff7eed806243e65d114f36e90b79974453cd57a421e1000fedfb67fa7fdb80c087c3000fdfb76e7dfbf70191179b7485bcdba42dea31310f3355690a7800000008000000000c8006f3dda3ce6f8fc06243e6ad214f52c88a786003dfcf7dffbf9e003226f436e90b79b7485bcdba42de81d213f345690a7800defb9f7be3f8fc0c447cdda229eae9310f336e90b7a104c53cc006fddf7bff77efe06223e6e9114f35e9087aaf4843d57a421eabd210f333001bff7eef7dddaee1888f8621e810afa1b7485bcdba42de66600277e7adffbff7f43111f37088a7842de886dd216f56e90b7ab7485bd57a421eabd210f55e9087aaf4843ccc211f3001a7f7f2371d7aff1888fa1b44c4fd0dba42de2d5215f36a90af99a014843c006df9ff3fd7daffd6223e88abd210f35e90878429eabd210f26e90b79b7485bd5ba42deadd216f333330019fb67e55d77bff1888f9b54857cc215f0453d157a421e86ad214f436e90b79860000077ed5fbf76fdf222f08000000400140002906249e6660027325fd5fbf7736f111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,24),(2,35)] 0 45 57 0x300193fffeff400000181378ab4853c95a429eadd216f40000000800200000019000cffbaf7ee400000c487c55a429e610b7842de80015f8ffdffbc00003111f0c0069ffbf9fd600000644dea75013f52c80878629e18a7a000dbf8ff5fef00000c447d5a2627e10af842bea75013f0853c215f56c98a7800000008080000000c8000efdbbb3f7a00006243e8449313f08007f7edfbfd3f00006049eabd210f156e90b7aba4c43d000000000200000000640037beed4fcaf80003121f35749887a2af4843d55a429e0000000001000000032001bee7fef75de0001890f9b64c53d5aa42be00a7800800802000000000c8002fd9febbf7fc0006243e679114f55e9087a924c4fd5aa42be1800ff4bdf6d6bfc000c093c8ba029eadd010f56e90b79ba4c43d5aa42bead5215f43568989f800081103606c0c000c80069255e0500180006243e675114f36a90af842beadd216f15e9087ab7485bd57a421e8a49313f001b3c6fefbdfb8001888f8421e671114f36e90b78421e10878421e1087aab4853c210f56a90af8421e61087800080100000000000c80069b95dbd337e0006243ead1313f56a90afab7485bd492627e00020000d0010200032001aff7d87fd3eb001890fa1b7485bcc00200000000000000640027fe7fdffbff7003121f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,24),(2,35)] 0 57 71 0x8295011f356e8087800000001000000000c8002fddff37f0000006243e610af8621e2ad214f4126c98a7800002080000000000c8004e64bfbbf4000006243e845d014f26c98a79344053d059258847c3000bdfbf6ef58000019117ab7485bc00008000010000000640037beef9729000003121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,24),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,24),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed24 : checkOwnerSeed 36 24 = true :=
  Free.cover_seed r36 (by decide) top24

set_option maxHeartbeats 0 in
abbrev top25 : Free.Cover 36 (Cert.seedSt 36 25) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,25),(2,35)] 0 0 22 0x221a1ab8485bc20003fcffef9bbff3ff8127ab8485bc20003fe7fefcbbff9ff8127ab64857cdb242be10000007fe3fd1fb8ffc487c20000001fe4fba7f93f890f9988484fc000f6bbf3a24fdebbe223eac1210f0d8028883c20000061be0db867c37890f9814453cc44c000000003fe77ffbb6227e0003fdff9ff7beffcb111f55890a786a844447e666809210f30000feffcffbeb7aef888fab04843c200006fbfcdf3f1befd812799864853c0001fbff3fefddffbe223e68c1210f33300003e7fcffbfb7fef888fa0400003cdf5f93ebf373024f3135422213f080000274e9d2a74e9d6045e100000f5bf7e97efd6fc093c2000007cae9cb95539f8907980000f7fc7757ebff7c447d0200000ef7cddafabbdd812784000003060c103060c3022f0800003d66106ac8a0f6041e26d016f094838093ccc12421e600001dff8fb2fcefdf111f355890a7986a844447e809210f000006f7cffbef7fef888f9986000006fddbf7ef5fbf222f0d8028883cc32429e000005ff9ff7ee7fdf111f3344c908f9a08484fcc000003ff37effd7dbe223e66809210f08000003b7bfebbf2ffe04de88a844427e66831211f000000efcefaef6fe7888f99824843c2000000070e183870e181179864853c000001ff37effddfbe223e6809210f08000000f6bfa7fdafee043e10000000047e83f51f2c487c000000ff3febfdefbe223e18000000fe7b9f7fefec89bccc0000007f3feffdf7be223e66821213f0000000fcffbff7eef888fa024843c48202de610a78429e60000000f9ff7debcdf111f404908799980000001c7fdffbfd7c447d012421e6821213f418908f80000000e7fdffbfe6c447cc842427e9074223e10878421e419214f3000000004dfbff7fe7888f99214053d04400000000bfcefffbce029e6000000001ff7fefdd7111f218908f9214053c2000000000ff2fffb7d811fa0c4847d012421e000000001ff7eefe9b111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,25),(2,35)] 0 22 31 0xc3669a221f55890a7a1364857c9c242de1b005110784007dddef9ab5f777bb024f0d8028883c35422223f30037f6ee0f3bff7fef888fa2924c4fd02001bfdff4333fbfea58937ab8485bcccd042427e66831211f0037deffcbbbff76e1888fa2138485bc9b242be10000037dd3ecdf36fbc487cccc300000000e3dbfffde791379801bff7ee7edffb6e6c447d5b242bead1313f43560908786ed54447e1b005110786c014441e12e11092799801b7b2fe6f5ffbff5c447c3001fbf7eedf00000019117ab64c53d1582421e64d9215f57090b79364857d5c242deae1216f56c90af986a844447e25520000000fe7f3bfeeef890799800b6f7fe170f7bf75c447c562429ead9314f0843c30007ea3f49f8cfc001910f86003fdffe9ff3ffbffb221f57090b79999998009fe7fe3fce5bff5c447cc582421e818007f77fb7fd7fe000c887d552427e4e1216f27090b786a844447e10006d7bfd2f57b5effc093c35422223f30800001ddebfebbdfff6241e619214f300067eb6cdfade7fcf888fa228c4c43c9b242be666000afdff9ff6f6ffdf111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,25),(2,35)] 0 31 41 0x316090879b8485bcdc242de6e1216f356090879ab04843c00dafb773fcff9ff06223e6e9114f0453d0dc242de6e1216f55890a7ab04843ccdc242de6e1216f560908799800bf57967f9b7b7f0c447cdca229e8ae9310f37090b7a21a304843cd582421e66006cfdae9ff7ecfbc3111f43609087a2b04843cdb242be1001ff7fbd6fd7fdfecc093ccd042427e6006efdef1bf7f6fed3111f37090b79b8485bd582421e6e1216f560908784005ebd7a95e3d7af5b022f57090b79b8485bc2000f37edcffa6fdbfd8137a22a11109f999a0c4847c00df7abf3b4bb5ff96223ead5114f56a88a7aba4c43d582421e20a7b64857cdc242de6e1216f0d508888fc20000079fe7f9ff3fff81378600000001cbf7efdf9f222f0037eaffc3f8ff7fef888fa21b64c53d15d2621eae9310f435890a7a2060073efff96e7dffffb226f27090b79998010db0fe4fdffbbf7c447cd0114f55890a7ab8485bcccd042427e6006f5dff9bf7fefadb111f0c43d582421e2c1210f0800fffbfd3beff7faf604deae1216f57090b7ab8485bcdc242deac930000f7ffee73efffff913799a264847d032429e6006ffddf8d95d6bddf111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,25),(2,35)] 0 41 51 0x5424005fefdbdfd4000003120f33e88a799f4453d582421e2b1214f56c98a786003468d183468c0003022f22e80a79ba4c43c316f0c00fb9fdf37ebec0006049eae9310f33000000008000400001900105b7a27bdcf0000c487ccf2229e6e9310f0843c30027ea3f49facf8001910faa5405bc962429e68660067f1ff8ff7960003111f30843d5d2621eae9310f27090b7938485bd5d2621eaa9213f340000800002000000019001b3e5b66fdef2000c487cce2229e1887842de4b1214f3300008000000000000190012bf7fe7fdfdb000c487ccda229eae9310f3357090b7ab04843d5c242de8ac1210f5609087800002080008000000c800df69bf3a25fdc006243e669114f33488a78b04843d4d2229e6e9310f37090b798429eac1210f5609087ab04843ccc3000007b7e3fbf97801911f800004040000000000c8000fc24f3eef9de006243e61800814040208050000c08fc214f0853c214f33330037fedfcfdaf97801888f82006cffdfdfd0000003026f37090b7a984453d582421e6e1216f37090b7ab04843cdc242de6600019000000000000320031364fcf7bf77e01890f8427e8ac1210f376909f9800408801000004000c8008fb95f3feff9fc06243e86e1216f14c908fa1b8485bd582421e819315f37090b7ab04843d582421e6e1216f20c98afab04843cd582421e006f5dd70dc4faff03111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,25),(2,35)] 0 51 71 0x6002d7fbd8ff0000003024f085bc562429e471014f25890a784003ff5ff8ff0000003021f0015debfcff8000001888f86000283d64504000003220f154909faa0404fd4f2027ead5013f26c98a7ab64c53c009fabff2fe0000006223ead1313f0c43c310f25890a7ab1404fc004805808000000006400436c3f9bf6000003121f3160908791c4053c9ba029e00008000000000000320033aeffcffb800001890f8621e471014f568989fabb4043c216f085bc216f085bc00d7fbbf1f2b000006223e189f915404fd5b2629ead1313f0008010020000000019001b6f7fa75df00000c487c313f0857da218800dd7bff2fefc00006243e1001bdf7ee7fdfc0000c487cdb242be189f99364c53d4da027eac1210f0000080002000000019001b6b2fe6fdfe0000c487c532423e6d9314f14c908f9abb4043c532423eae9310f14c908f8ac4853cc0004000010200000064002d9dff85c3dc0003121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,25),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,25),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed25 : checkOwnerSeed 36 25 = true :=
  Free.cover_seed r36 (by decide) top25

set_option maxHeartbeats 0 in
abbrev top26 : Free.Cover 36 (Cert.seedSt 36 26) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,26),(2,35)] 0 0 22 0x84dd215f08000efbaf9f54fbeebe049e1800007f777fb9f7ddfc88fcccc12229e60007fbff4fef7cf7b7111f40c5bc300017fefaff7dffbe9911f86ac4c447e618000037ef5fbe7afdfc88bcc0007f77ebfdf71ff7e223e661ad0f112784000000330009800cc3023f30e90a78600000002dfebdbfdbf226f0000fdffaef7eeff9f888fa186ac4c447e6695114f00007dffaff7e6ffdf888fa18400007eb79fc6f7fadf024f3424e02211f300003dffaff77abfdf888f9869c6c443e180000febe7fb7ed7fec89bc20000152a44a150a54b8117984000002ee1f671bbb8f023f412909f80000effc77bfe6fefc447d492627e1ab13111f8400001fe7cfecfdff9f024f300000dffaff77effdf888fa10ad0f10a78600000ffddfeffc7ffb221f08000003efbc5dfd8fbe049e600000bff5feffcdfbf111f3306908784000003468d0a3468d3022f30843c000007febfdffaff3e223e680d210f08000007ff9ddffb3ffe049e80d210f340690879800000bfd7bbbf2fefc447cc2000000c387061c2871811798000007fd7fbff77efc447ccd01a421e000000ff5feffdefbf111f3069087a2b484fcd03a429e109f8000001fd7fbf76defc447cc35626223f340e90a7a09484fcc0000007eafdffbd67e223e10a79840000001fdcefe7fd3f021f412909f920404fd01a421e60000001e5eaffcfdbf111f3212909fa034843cd03a429e80d210f00000007aff776ff57888fa074853cc83a429e825016f00000002aff7feff9f888f99074853c912029e180000000f5fbf7efcfc88bc00000006bfdefbfe7e223e666000000015feffdff9f111f3412909f920404fd01a421e000000005beffdffaf111f406908784000000005603909d87121f43a80b7a10d01108fa034843c00000000afdfbbfe6e223e221d214f1e12111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,26),(2,35)] 0 22 32 0x115a2627e84dd215f56e90af86ac4c447e661ab13111f98033feffd76bfb1fefc447d15a2627e8add215f08013264c991064c9906045eae5216f56e90afab9485bd5ba42be6e5216f30800003baf9d55fbeebe049e6825016f006bfdf60f74fafddf888fa2ba4c43c5a2627eae5216f0853d58a421e6ae5216f57290b78400079fdbd36b7e7f6f024f0800003e17b09f81fc2e243e180000000f5dbf7efdfc88bcc1a421e001ffb77476f7dff3f111f5749887a221ab9485bccccc210f004ffdf7a7d7fe7f4f888faba4c43c314f56290879ab14843d58a421e1803d7f7fb7f2feff78c89bcc2007fc7efe8e5ff1fbf8127ab9485bd5ca42de6612e1109279a034843c01bcf7e8b39be3fd7e223ea22004fdfffdfa4000003310f5629087939485bd1ba42be1001fd8fec7f03fb1fcc087d5ca42deae5216f3330e90a78017feebd7b96f7fefc447d5d2621e10afa964c47d09ca42deac5210f0c006fffb6bfd3ffede6447e6666001df9eb5febfdfd3f111f4426e90af99834843ccc003ff3febfdbfbdf76223e88ae5216f5629087ab9485bd5ca42de4e5216f56e90afab9485bccc200000fafefb75eff7f890784a41c249e6000ffbb51f2af17fbf111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,26),(2,35)] 0 32 41 0x22374857d103262beadd215f37290b79064c57cccc01bfe7f6b75dfaf706223e2a9116f44568908f9b9485bc9d2621e86e5216f562908786d06c443e6e5216f341a908fa0d4847cccc013992faafdfbb9b06223e6dd215f43562908786c41c441eae5216f080000068d1a1468d186045e6610878037eefb97fbbf7f60c447cdb2629e10b78229e8ac5210f35a90a7ab14843d58a421eadd215f080005c02e01500b8046243e2dd215f47090a7b74857c3620e220f30800001dbaaf977df6e6049e6600d37abb5a66fcfbb3111f36e88a78421ea2800effbf79fefef8003310f40c01eedffe3fddbffde644de6e5216f56e90af84003f7d9f8fa3fdf67b024f3333006ff97f8bb5faff9d888fab54453c215f56290878429e1b10711079b74857cc96878853cc20000017fa6e7f6ddff812799a09484fccc01bbf6fe1fdfbb6b36223e86d9314f436e90afab14843cdba42be640d210f412909f998017fcff55fbff7bcbc447d58a421e86ac5210f080169ffed37dda7ff86049e6dd215f57290b78600f76fff5aeedffeff226f0c017fffbfb75fffeffe447e6e5216f56e90af84000000330009800cc3023f0c00001bf7a7dfbd7efe445e600defbbe58a5fcffbf111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,26),(2,35)] 0 41 51 0xcfa229eae9310f574988792d4853d5d2621eae5216f3400000000000500000190037faebd7b96f0000c487c210f5749887842beae9310f42680878421eae9310f4000001000000000001900277c7ad7fbff4000c487c55a427ef12004ffcffaff7fec001890fab14843d58a421e6e5216f5629087aab484fccd13a423e00200440c0000200032006ffcda8f95f8a001890faba4c43d5d2621eac5210f36e90afaba4c43c9e2427e4b5214f5629087ab14843d5a2627eac5210f3006ef16faf57f6b001888f8429e18a7aba4c00ca0659941eb30006441e10a7aa4405bc214f0853d158a421e610a78037becfd6f8fe3c00c447c58a421e8dd215f0857d58a421e6e5216f5629087ab14843d462621e1ab13111f800002000000000000c801b3e67ebbdfbbf006243e46661114f0843cdd2621e4b5214f300000000000018000190017f8f7d7fbf37f00c487c216f36c98a79b9485bcdca42deac5210f5629087a274847c004008010082840006400d3fbeb1b8ebd7e03121f0453cc215f0c53cdca42de6e5216f37290b7ab14843c2007dbfdb8cf37fb70189379b9485bcccc482629e6009cd9f35def5dde03111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,26),(2,35)] 0 51 71 0x45d2f8c43c912029e24e1014f002fbdffaff0000001888f8b14843c55a427e2ad213f156909f98ad4853c0137e7febf50000006223e10afa9f404fc458a421ead5013f006efdbf8ff6000001888fab44c4fd4fa027ead9013f26880a7802002008000000000c8009fe7faafdc000006243eac5210f323280a7abc4043c216f568989f842de2ad213f00008000808000000190035beef9729400000c487c53a423e2b5214f52c809f8b14843c004008010002000006400db9bfc5fee800003121f568989fab14843c215f0857d58a421e10af842be0000001300000000032006afdf60ff4e00001890faba4c43c5a2627e4d1313f0853c8e2023e62b5214f0c53d00100000000000000064001efb7747ef600003121f5749887ab94043de2288013ef7de9fdfe00006243eae9310f0c4fd58a421e6108fa924c4fcd492627eac5210f524989f9800000020000800000c801bc77e8b39be00006243e18037f5efd47b000000c49bcdca42de6e9310f0857d5d2621eac5210f0c01ffa7fd3bdfc8000604deab5214f0853c36c52023f5629087ab84043cd000800040000008000640085895f47efc80003121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,26),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,26),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed26 : checkOwnerSeed 36 26 = true :=
  Free.cover_seed r36 (by decide) top26

set_option maxHeartbeats 0 in
abbrev top27 : Free.Cover 36 (Cert.seedSt 36 27) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,27),(2,35)] 0 0 20 0x2060001ff5edfdbdebfe3226f0d60a888fcc300000ff5ef6feeebff9137a2c484fd052427e88380c423e0001f7fedf5fd9ef6f111f558909f9840000e7ebdcdd6f9faf024f0800007efb3f9f47fbee049e695114f00007bff6f6ff5ffbf888fa0429e180001fd7b7f6fdaff8c89bcd162427e10a7980001dbfb7f7fcfadfc447d03582a223f0c00007fff373ef7ffe644de608a780000dffa7f7feffdec447d03582a223f0800003bf7bf9ff3effe04de6000017fedfdff9ff7f111f3450908f84000004891204489123022f3000003ff6feffd7fbf888f86b054447e1800001fee7f7ff9ffcc887cccc42429e000007fe9fdffb7f7b111f308000004993224c91326045e811210f31090a7800000ffb7f7fcefdfc447cc2000000ff6f6fefeffd81279844843cc22421e22200000007df5ffbcf7f314f000000ff6f6ff5efbf888f84000000eedfcfebcde3026f458909f9a044843c213f08000000013eb9f7cf9e243e000000fedf5ff9ef6f111f334089087984000000489102448113022f40890878000000fb5f7fef9dfc447c214f0853ccc0000007dbfbf77f6fe223e6829213f241622014f202809f921404fc300000001efefff7ebb910f88e4847cc42429e0000001e9edfebfd73111f3216809f9084853c90a027e1000000032644993224c08bd052427e0000000edf9bfbfc7f111f3344e808780000000b7f7feffdfc447c210f0843c014f3414909f80000000b7f77effcbc447c2000000002c48b162c181179084853d12a027e429213f114909fa0a484fc452427e00000000dfcfbbfc5f111f10890878029e485013f0c000000019fbf7ebdde445e421214f108908784000000008fd3f5fe6f024f080000000122858b160e045e00000000dfd77bc72f111f21090a78029e00a7a0a484fc442429e229213f000000002fe7ddfe3b888f9084853c4c442429e000000001fddfbff6b111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,27),(2,35)] 0 20 28 0x2b44c4fd0310f56c98a7aba4c43d02003fcfff6e679ffef18137ab84857d5c242be1b20911078200003fdf1fcbe3ff7f024f30453cc22421e829213f0011fbff2fe79dbe3f888fab44c4fd5d2621e84e1215f0c0047e223b101f80006447e81ac15111f86b054447e1b2091107998400003c78d1c3c38f1f122f3333331090a798007e9d7b7f556b5d2c447d5d2621e18009ddfff5f2bfc000c89bd1109c242beac9210f27490b79384857d5d242deae9216f57490b7984ac2c249e08a7800fdcc635d4faffdfc447c592421ead1313f17090afaac484fc9c242be4e9216f57490b784001ff56fde8dffd5bf024f126412210f330400007efb3f9b67fbee049e666080000007e6f37cdf7fc093cc22421e621214f0003faff27ccd9783f888fab04c47c9c242be18003162c10b122c588c88bc20003fefdef6e7fbf7f811f84000fff5fdf8effd7ff023f08000448912204891226045e688b054427e1ac15111f99884853cc1a229e000ff7fade9acaf77f111f55c90a7aae4853c9c242be1ac15111f9384857d5c242be86c824421e6660006f7fc5fd733ff7f111f455c90a7a186c824441e6100000017e7f7afdbffc483cc42429e0003e7bed7dfbbef7f111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,27),(2,35)] 0 28 33 0x15a2627e8ac9210f27090af8601cfbffedb9f7fffe3226f57490b786017fffbfdadfffefff223f0803bff7bfb73fef7ffe04de64c824421e610000050a142050a142c08bcc200001bfdad6fb5eff7812799a084853d052427e601b7f7faca9bc0f77b111f5749887ab44c4fd1c242beae9310f0c03fefbf7bbbffd8006443eae1215f57490b7aba485bc30077feffe6cffdffed9137993209108799840000292d494a4b525b121f33308000000193224c99326045ea11210f414909f8069fd7f9366ecbc1fc447d45d258c43d5d2621e18079ddfff5b3bfc000c89bd1592421e8ae1215f5649087aba485bc9c242beae9216f17490b7aba485bd5d242de610000038706143870e1c08bc300000000ae65f72fb9910f806fdcc63594faffdfc447d15a2627eae9310f4427490b7a06017fffbedf5fffefe3223f0d9048883ccc2000002448902244891811799999a0a484fcc033f4ebdbebab5ae96223e8ae9310f1649087ab84857d5d242deae9310f0c02ffbbfd3d3f77fac604de4e1215f0d9048883d5c242be10000f5fff7e3efefd7c483c3582a223f3314909fa0a484fd052427e0123f7fe5f8f3b7c7f111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,27),(2,35)] 0 33 39 0x16490878b44c4fc310f37288a79aa4c5bcdd242de18b786b844449e6e1215f333330096f8ff4eeff9deb1888fa2b84453c36aa2221f56490878421e88ac9210f37090af8601fdffde5fdbffbde3026f37090afaba485bcdc242be68b1213f0853cccc0317cd6c9bbdf7d646223e6d9314f45749887a06016bf5b59adafd0003223f5749887a2ba485bd5d242de6e9216f0803eecffd19bfbb3ff6049e6100003ff2c7f65bffcac093cc200000fe7cdecfdbf9d8127988880000001e7d7fefbdecc53c036b61fd1dbdc7fcf6223ead1313f0453d037ab2223f0c01f4efa71d3be80006443eae9310f35c90a7ab24843c300f6ffaf67edff5ff1913786c824441eae9216f57490b7aba485bd5d242de661000000122040912244c08bd022421e66601bf439ec54bfbcf0f111f4085bd5d242de886e1215f0c03777bdcaeb7bdddc6241e6e1215f37090af86b054447e6666601acf7fc57d7b3eb7f111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,27),(2,35)] 0 39 46 0x53488a79b84857c37ab2223f0c01f4eea73d3be80006443eae9310f55c90a7ab24843d07202deac9210f37490b7ab24843cdd242de666000020001080000003200dfa18f62a5fde001890f8ae4853c210f25c90a7ab24843d592421e60140080100802410032004ff3df67a7ecf001890f8b84857d15d2621ea49313f0c01a7efbb0fbf760006241e6e9310f37490b79ba485bc35c22224f346490879ab24843c000004002000000006401b5b0decedee3fc03121f37a88a79b64c53cdb2629e6b9214f3649087aba4c43c9d242de6e9216f27090af9ba485bc314f3333300000800000004000190026e9e3b6f7fc9280c487d10216f36c98a7a1ba485bcdd242de819315f0803f1f7ee3ebfc7de06049e6e1215f33330096f8fb4eeff9de81888f9ae4853c572429e86d9314f5649087ab24843c210f5649087ab24843d0d92421e180735f9ab4d7e6bf20c887d592421e6e9216f3330c000077e79fbf76fd06445e6009f071ad7d74bff03111f57488a7aba4c43d11592421eac9210f45749887ab24843d1592421e1806eebff12d5d7feb0c49bcdd242de6e9216f33308000009122408912206045e66009f071cd7d74bff03111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,27),(2,35)] 0 46 53 0x218a78a924c53d4ea221e2a49010f52498a7a924c53c90a22be2a49114f52488a788ba4c43d00100008032010000064016ab8b002d5700003027f36c98a78621e6e9310f57498879b84857d592421e8c9210f00200400800042000190048f5ff97f3ce0000c487c200dfd6fea7e4000001890fa924c4fc3009af05325e0a600019107a0bd59109faa0405bccc210f00100040000100000190067e9d7b7f7568000c487d4f2229eae9310f27090afa114043d5d2621e4b9214f5649087ab24843cc314f0000026004040000019006fdcc635d4fac000c487d4dd198c43ccea229e6d9314f17090af8a04c5bd48a02de4b9214f57498878b24843ccd0b2623e6000000008000000003200d3f8ff27cdd94001890f9ae4853cce2229e62e8c4621e4e9216f52080b79204c5bd5c242be1807fe53ff4b7ff9000c093cdd242de8c9210f0c00005b72bb97d48006443e0000040000110000032005ff8fd4e4775e001890f8229e10a78601cf76f9cedf3d0003024f0853c36e56023f0853ccc002400010010000006401acf6fc5fd7b3e003121f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,27),(2,35)] 0 53 71 0x2b44c4fc572429e84f5013f276809fab44c4fc0080104208000000064001ff68cdbc0000003121f568989fa2ba4c43d502027e224d9314f0000210008800000019004d6c3fb3b4000000c487c2005e4fffeee000000181378ae4853c210f23c80a79394053c9aa029e2c9210f15c90a78027f9ffb3d2000000c447d5a2627e8e1215f0043c8f2029e4f5011f1268989f9364c53d5d2621e2b9214f5749887ab44c4fc0000400021000000064019f439ec548000003121f085bd5c2027ead9013f158909f801042004000000000c80359eff8bfac000006243ead1313f0c53d4d2021e4d9314f568989f8b24843c45eac884fc592421e8ae9216f0000100000000000019006db57f97e2400000c487d5d2621e10af842be10af9364c53c215f57280878b24843c000000010080000006401a3f5fe4f9b800003121f568989fa9f404fd592421ea65014f57498879364c53d592421eae9310f158909fa001002084000000000c8037ae631aea7800006243ead1313f0c53c8d2029eac9210f300200c10800040000190067a9d7b7f7500000c487d5d2621e2c9210f57090afaba485bd5d2621e4d9314f26c98a7ab64c53d00100000000008000064012377fe5fcf300003121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,27),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,27),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed27 : checkOwnerSeed 36 27 = true :=
  Free.cover_seed r36 (by decide) top27

set_option maxHeartbeats 0 in
abbrev top28 : Free.Cover 36 (Cert.seedSt 36 28) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,28),(2,35)] 0 0 25 0x42de2b5213f5669087a2b34843d59a421e1b30b110786003fff3f5f9bffcff3223f57690b7abb485bd5da42dea8b45c6003fff5fdfa3ffd7ff223f0d68b888fccd05a427e000cebfd5713d7faff111f0857d59a421e88ab5213f08003b7e7f2f4bedf006049e18007ff7f37af7eff70c89bccccc002e1f7bbf7b6ffd7e223e886ae5215f27290af86cc2c441e180001ff5f76fbdebfec89bcc001d9febbf3deffdfe223eaad884629e1ad17111f86b45c447e660007effcdfbf77feff111f55a909f99a2d484fc42a421e625214f0001f7feefdfdbeb7f888fa199894853cc4a429e0001effddfbfd7fef7111f455a909f986cc2c441e695114f31290a7980003aff77eff9fe3fc447cccc4a429e00006ffddfbff7feff111f30c00007bf9bd7ff7fb8644de1ad17111f8229e00002ffddfbff3feff111f3452908f9854843cc00001ffbbf7febfdfe223e6815210f40a90878400000e7fd3bf9efcff021f40a9087a054843cd0a229e00000ffdde3fb6fef7111f08000004a912254a9506045e66000007fddfbff77eff111f433340a9087800000ef77effdefbdc447cc84a429e10a79854843c000003fbbf7fefadfe223e666000000fddfbff7eeff111f416909f8429e10a7a054843c214f33416909f8000001f7347fdfdafc447cd02a421e682d213f40a90878000000f77affdeebfc447c84a429e815210f330000000eefdfebfe7f888fa0b484fc3000000066fddbffd71913798000000337effdffbfc447ccc210f300000002efdffbfb3f888fa054843d02a421e815210f414809f9094853ccc00000002bb2feffd7e223e82d213f1004fc2000000008ccce7672b810f8000000075effdf7b7c447c47a423e491014f3000000006fdbfbff77888f90a42100a78894853c8868447c4d05a427e000000001fbff7fedb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,28),(2,35)] 0 25 34 0xad1313f16c98a79a1abb485bcdda42de66666017fefbdd736f7eebf111f45669087a0603dbfebddbb7fd7fc3226f57690b7ab94857cc36616220f333301bfd7feedcdcafe7f888f86d94c443e1887a2b34843cd9a421eaed216f0853d59a421e4ed216f56690878602dfcdf99dbf9bf743126f0c07fdffedbb7ffbffc6443e666660367652cddbff71eff111f44568989fa2b34843d14db108c53d59a421e6e5215f57690b798429e6003f4f7ddebbf7f6ff111f51101b5ffffeb980000019887aba4c43d59a421eabd214f0d9858883d5da42de1af131127840254a952850a952a57022f0c039dffff9e3bffffbe44dea8b45c427e666037deefc5d17f5feff111f4457290af93b485bd5da42de4e5215f0d68b888fcc25c22124f300bff7f8cfcbbbff7f888f8b04c47c57a429ead1313f5749887aad484fcc214f27290afab94857cc200003ff5eed7fbebfd8937999894853cc00769bfbaf5eedbcfe223e882d213f5669087ab34843cccccd05a427e007fef35dfb5f7fe5f111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,28),(2,35)] 0 34 43 0x4d15c24deacd210f5749887ab34843cdca42be1ad17111f9800000000000080000c806ffd7dbb77fa7fc06243e6f1114f456690879bb485bd59a421eacd210f0d68b888fcd05a427e036fefa5dfbff6fe03111f430df2d888fcd7a429e4e5215f566908786bc4c449e84cc2c421e66027f6fe1dfbff77e83111f337488a7abb485bcdca42be6ed216f37690b78403b7e7f4dcbedf9fc3024f0d9858883c35a2e223f30d68b888fcd02a421e037beff95c3f97fac3111f4437288a7a1b94857d5ca42be1000015fea6afddd7f8c093ccc84a429e180000003b7edff5fb8c89bc069fdff9bf7dedd5c6223e6d9314f5749887a0403bfbffc573f7ff9c3026f37690b7ab94857cccccc06ffdf7abf67e3fd66223e2bd214f15e90a7a1b74453c20171fb9fccdec00001890fa1bb485bd159a421e6ed216f57290af9b94857c2000037efceddf9dfbd81278429e6215210f30039a7eecbdefbfa6d888fa2b44c4fd1159a421e1806df75e72cbeebdf0c49bd5da42de1b30b110786cc2c441e10058cfdb11e3633f6cc493ccccd05a427e6037defe54d1fe7fab7111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,28),(2,35)] 0 43 53 0x57498879364c53c97a429eacd210f004008010000440001900dfebfc67eddc0000c487c57a429e10878421ead1313f574988798429e10879a000000000200000000c804769bfbaf7ee80006243e64f9213f27690b7aba4c43cccc06ffde6bbf7bec0006223ead1313f085bcdda42deacd210f5669087ab34843d59a421eacd210f5669087aba4c43c3001ffbafefd3ff8001911fa21800040000008000000c80699c7faae27ae0006243e6d1313f566908784032648991224c98003022f5669087aba4c43ccc0400000000000000064017febbd9fbfb78003121f0453cd59a421e1a91f110f800048030108000000c806fd9be3b73fef8006243e46d9314f556c42314f0d60d809bc5ca42be6666000000210000000003200bff76e6fdefb8001890f92f4853cdda42de666109f802004008000020000c806ffdefbaf77e52006243e6c1311f337690b79a394857cdda42de6ed216f37690b7860001ff1fdfafdfd003223f33000102000000000001900df7ae7764df4fe00c487cccc0100200600001000064037fefdcdfbfe6dc03121f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,28),(2,35)] 0 53 71 0x1364c53dc24017bebfddf80000003121f16c98a7a9b4043d5c2027e0000004000000000032013ff7deefd0000001890f8af4853c57a429e2bd214f0979e809bd5da42de4f9014f16c98a7800024008000000000c800e69fbbaf60000006243e2cd210f3534809f980cffbf777ee000000c447c216f005bc216f1669087ab34843d5d2621e008010120200000003201aef7f2a68e000001890f8621e2bd214f336690878029e2cd210f000000000008000001900dbbbbf77e3800000c487c215f56c98a7842be008010020000000003201bbd7feefcd800001890f84037bffdf5eb0000003026f0c43d159a421e6cd210f53480878029e469014f25e90a78a96404fc9b2629e0363652cdfbf800003111f568989fab44c4fd5d2621e6ed216f57498878421eae9310f5749887aad484fc0000010000000000064003d4f7ddfbbc00003121f0453d5d2621eacd210f0c53c54a423eaed216f0c53c2012a54a9428540000181178601ceffffcf9de00003226f000000000004000001900df3bbf1765f80000c487c3013dbffeeb580000018907ab44c4fd5d2621e180fed2ffe7ede40000c09bcdca42be00b7a944043c97a429eab1016f5749887aba4c43d0c0400410000042000064011f470dd7ac600003121f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,28),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,28),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed28 : checkOwnerSeed 36 28 = true :=
  Free.cover_seed r36 (by decide) top28

set_option maxHeartbeats 0 in
abbrev top29 : Free.Cover 36 (Cert.seedSt 36 29) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,29),(2,35)] 0 0 20 0x61b40d11079998a4853c0003bff5beff9ffbfe223ead1313f430c98af984ac4c047e601215f30090af98c484fc0000bfe7bedfd7bbfe223e666a01215f30090af9864843cc32421e600004ffbde7fe5bdff111f333454908f99804857cc35c32223f0453ccc1a423e000007fb9f7be9f9f7111f3340090af9800007fef7dffa7f7fc447ccc32421e619210f40c9087a004857cc32421e66685114f000003fced9df77efb888f9a064843c2000002c82603b21d91890f86000007df977efd7bf7222f30c90879804857ccc32421e1000000065592ed976cc487cc32421e000005fb573deb7d7f111f3345c909f99800000feb7defbef7fc447cc2000000eb8fb5cfeae7811f90a4853c852429e429214f41490a78864843c000003f7bef5d9bbfe223e610a78429e10a78429e000000fbdf77efedbf111f12098a7901404fd00242be6429214f0000003defbff7f27f888f9a064843d062427e801215f20c90879988c484fc00000066bebedff2fe223e66405013f084fc000000373effdf7bfe223e10878421e429214f0c0000001f3efdfbf5ee445e108788c484fc00000013beffd9f9fe223e6601215f124880a788c484fcc0242be00000003d77fe7fd3f111f341490a7802de2481014f40090afa0a4853c300000000edbf7f18db89378421e000000038f7eef70bf111f120908f88c484fc812029e495014f1311490a780000000755fdaff73c447c452429e405013f3000000006dbff7fef7888f98864843c862427e4853000000002abfff5ffb812790a4853c432421e000000001f7eeef9f7111f20480a78842be000000001f7f6ffdfb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,29),(2,35)] 0 20 30 0x3568989fab44843d5e242de84e9215f0c07fbffd7be7ff7ff06443e1b40d1107abc485bc3681a220f08000dfcefa67e3bf9de243e401215f30d70c888fcc482423e619210f017beaf9e89fb1fee7888fa2b44843d1110c3262beaf1216f080058b162848b162c5e045e100003aeff7d5dbffebc483cc01fb3db736bfdffbfe223e8ae9310f0857c582429eae9310f0843c3007ea3f58fa4fc0001910f8600fffc7bde2fff1f83223f27490afabc485bc80242be401215f0400001bffaa5ff56ffe049e629214f0453c004d3ff71eddddf3fe223eae9310f457490af93c485bc9e242de18001fbf7e7dd9f7efdc88bc200006ebf65bba7dd7f890f9864843cc00ffbde7aeeedffbbe223e810a7a064c57c35c32223f08000024489022448916245e629214f0843cc32421e003fdbfb5f7beffc7f111f154908fa1a1ba0110af8400013ffd877db4fff7024f0da068883d032421e241211f000eeffdebbed7feef888f9a344843d0c30005bffde7bb7ffbff913799864843cc52429e000adffbcf7eeefdff111f430d70c888fc2000000e807002a01d1890f860000ffefdf7f6bffdf221f318909f8001f7fef7ded3ff7fc447d0ccc3262be401215f40c90879804857cc52429e0003deebdf7faff57f111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,29),(2,35)] 0 30 38 0x16090a78629e6e9215f36090a793c485bcdd242be6e9215f080005c02e00700b8046243e66606fecefa5f7beffcf3111f36e88a786dc8c249e501315f37890b7a9f48003eebdf3275d7bee624de61b40d110798400000dff953ffab7fb024f310c908781bff7f6e7debb3e7ec447cdd242be62c1214f37490af93c485bc210f0c0ffbbfdf9efff00006443ead1210f37490af9ba4857c302ffff7de7bfffdfc1911fabc485bcde242de1b40d110798429e231213f3027e0d79e3bbf7b6ef888f86dd54443e2d1210f568908793a4857c302ffff7debbfffdfc1911f93c485bc303fefff7abbffdffe9910faa3a0110af860007efdf977e7dfbf7222f33118909f81bdf7fc95d7dbff5fc447c315f1689087ac04c57cc9e242de181ff7febf6dffefe00c887cc9d242be401215f45c909f9004857ccc04ffbe7736ffdf7a7e223e18135e0a66340000000c883d5a2421e6e9215f27890b793c485bc3681a220f0da068883c9e242de61ae19111f8600001fde5d7ffdbcff226f20090af988c484fc0dff97733afdd97bfe223eb01315f327890b793a4857c2033ddfe7ab3cf77f9f8127860000377f9e71abfdf3225f20090af99804857cc0242be06ffdfebd67fe7ddbf111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,29),(2,35)] 0 38 46 0x38088a78605dfce6fd777f80003223f57490af9ba4857cde242de181ff7fdaf7dffefc00c887d0de242de606ffde63df57eff003111f3085bc203ffeedcefbffc000189379bc485bc303feffd5efbffdfc01910faba4857d5d242be1001f7fe3e7dc7dfe00c093ccc0d7fbf37b4efdfb006223e08a79b04853c552423e081fadbf7535fe80000c093cd20262be66f1216f37890b7ab44843cccccc0dbabfa3badbd7a806223e66f1216f37490af99ba4857cccccc0dff9fd7bcffda7806223e7012017ff7dbefa000000189079b44843cd82429e4e9215f28098af8407ffffb2df7fff7503026f27490af9bc485bcdd242be6819315f33037fe3d9c7bdf6fc81888f9c04c57c582429eb01315f37890b7abc485bcccccc0cffbff6bebbc7fb06223e6e9114f37488a79404c57cda2421e64f1216f27890b79abc485bcc30000f7faefafeff7e19137840000cefd595fef3bc3024f33418909f81b4f7e673dfe37e70c447c5a2421e6c1214f38098af9b44843cda2421e501315f0da068883cde242de181effff797dfffef38c89bc301fbf7ef4bbf7efdf1911786d034441e6f1216f37490af99a0c484fd032421e06fb5de8571debfd63111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,29),(2,35)] 0 46 56 0x16090a798423e4d1210f16090a781bf77faf5dff00000c447c5a2421e08a78b04c53c314f0857d5a2421e4f1216f16098a78629eae9215f27e809f8629e301315f16890879304c53d5a2421e4f1216f0c53c3001e7f7f2fbd900001911fa001b8286c3deb80000c447cc582429e6f1216f37890b793c485bc982429e4d9314f56890879bc485bd5a2421eac1214f4037baaf9e8bfb00001888f98421e701315f28098af9c04c57ce0262be4c1214f26090a7a01bf67b6e6dffa0000c447c582429e901315f36090a7842be2c1214f37890b78421e1b537010f9304853cde242de6606269ffb8f7eec0003111f48098afa404c57c9fa427e4c1214f28098af9bc485bd582429e806ffcef3d77f6e0003111f33c88a78c04c57cda2421e1bf5d111f99ab44843d0cc09f6aff6beffc60006223e608a78229eb01315f0853cc214f0853d0214f4036ee9fdeb3bd7c001888fac04c57cd82429e6c1214f3689087ac04c57ca0262be501315f333033d6efde7bfb76001888f9c04c57ccda229e66f1216f37890b79bc485bce0262be868806dfce5bdf7acfe003111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,29),(2,35)] 0 56 71 0xde242de42d984629e2c1214f0c57c315f14c808f802de2e5013f27890b7862be2d1210f0143efece700000001888f8ae484fc92a029e501315f15c909f91c4053c45a2421e2b9213f16c809f8ae484fd009f6bbd2ae00000006223e18a7aba4857d4da021e46d014f57e80879394053c0dfd9df5bec0000006223e2d9314f26c98a79404c57c9da029e067fdfdbdf70000003111f0c0d76fff7bec000000644de8e9215f16090a7842de2d1210f085bc982429e2d1210f031eabfdefb8000001888f8b44843c572427e2d9314f26c98a78429e264c1214f16890878037f6fad5df000000c447c36eaa221f0857c5a2421e10af9344843c9ba027e301315f0c43c0dcfbfe4bebc000006223e18af8b44843d60262be6859010f23e808f99344843c04efbe773efe000006223e18134e0a663c0000000c883d5a2421e8e9215f0053c016f37e8087a96404fc9aa027e606fbcbb99f7e800003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,29),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,29),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed29 : checkOwnerSeed 36 29 = true :=
  Free.cover_seed r36 (by decide) top29

set_option maxHeartbeats 0 in
abbrev top30 : Free.Cover 36 (Cert.seedSt 36 30) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,30),(2,35)] 0 0 21 0xcd0c30001ffde4f7fdfbcfd91379998d484fc000737ef3dff3ff3fe223e886605215f20290af88d484fc00036fefbdfbb7f7fe223e866605215f0c0001ff79bdfedef3fe44de6895114f31690a780002bfdf3bfd3fef7c447d115a423e6205215f320290af99844847cc22423e00003ef7deefc7fadf111f3330853cc00007befbdffb7b7fe223e881d210f334488a79814857cc5a429e62d214f00000f7bef7feefd1f888f99874843c2000007ff6d7fed3ffd81279014857d06a427e62d214f000007dbef7fed7dfb888f9a2f484fd03a421e8bd213f40e9087a2f484fd17a427e6109f800001f5e51ff7debfc447cccc83a421e1800000ef37bff7ce7fc89bcc0a42be000003d6dedfdfbbff111f3320e90878427e10a78000007df7bff796ffc447c2000000796f3ffef28181379094053d15a021e41d210f30000007bef5fcff5ff888f9a0d484fd03262be6405215f300000019ef7feef9ff888fa074843d03a421e00b790d484fc85a429e600000035decf5ffbff111f321690a79014857c85a429e108780000005f7bff3fe6fc447cc902023e22d214f00000003ef7feffd7f888f98874843d00a42bea1d210f10e9087aa4405bc85a429e235213f11690a780000000713ff5fadfc447c832029e445211f24480a7a074843c00000007bdefbbf77e223e22d214f11690a78029e235213f40e908780000000763fb7fef7c447c85a429e415013f0053c85a429e805215f000000006f772ffdf7888f842be6108788d484fc00000000bdffbff2ee223e626000000001effddfbfb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,30),(2,35)] 0 21 32 0x5aa421e2d5210f327690af9a014857ccc80a42be0cffbf77dcffcf7bff111f16c98a79364c53c9aa421e1818ffdf1f79e3ff7c0c093c303283d64403acca0c1910793d485bc3003fffde6f3bffbcff9137a014857c80a42be66681d210f02ffdfb9af3bee2dff888f9aaf484fd5ea42de86af5216f57a90b786d43c441e1af1b111f840002a54a942a54a953022f30d78d888fccc3a421e26882462de01efbfe5d0be5febdf111f56a9087a924c4fc300ddfebbaf4777fa818127abd485bd4978d884fc80a42be1af1b111f9814857ccc114f00ff5ffbef272bf9ff888fa20d484fd10cd00a42be610879874843cc5a429e00ffbcd7dee7dff977111f15e909fa22b54843cc3262be66002fbfb7def7dffbff111f4524989fa186bc6c447e100007fb617b6c3fed8c093c214f31a909f9874843cc5a429e002fbf77def3dfd37f111f56a9087a06bc6c447e1af1b111f86d43c441e18005ff7ef79f7fdfbfc88fc4978d884fccc0a42be6001fbbf5d65dd7fbff111f3433308001befdf3cf9f7dfbe043e180005f7fe7bfb7dffbc88fcc6a427e000b3fd7de7edffbff111f4330c000fbf6ebdfaf7ee06445e180007f6ff7b7d7dbffc88fccc3a421e0005bfb7deff5ffbf7111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,30),(2,35)] 0 32 40 0x288837bdbff77b0000000cc43c303083d66407800000191079b54843c9ea42de4ed215f0da878883cd178d884fcd06a427e60dbfbeb5deffdbf9c3111f30453ce0262be6d5210f36a9087860f9c6ef65ce377fb03225f37a90b786d43c441e1b50f110786d43c441e101e7f6fcb69f9fdbf0c093ccccd06a427e60df7bf94947f9feac3111f37088a79b14853cdda42be6f5216f37a90b7abb4857c35e36223f30c0003ff78bdffbef3e644de60dffbfc65edddffbf3111f58098af9404c57c9ea42deaf5216f33320e9087a2f484fd43a421e42d214f306ffdffbcf77e52dbd888fac04c57c58a429e2c5214f16290a79404c57c9ea42de10a7ab54843c9ea42de4d5210f0c191008218880410e0604be183e71bbed338ddfee0c897cc80a42be6660d9d94b3ceffdc7bff111f16a9087842deaf5216f16290a78ab4847c5aa421ead5210f0da878883c207ffffe6eb7fffcde18137abd485bcdea42de1806e5f72f197dcbee5c887c36a1e220f0d78d888fccc4480000007fadffdef7ee427e0d33aff5d44f5febff111f58098af9404c57d5aa421eaed215f37a90b798400012e29504b8a5c53121f20290af90b4853c48a423e0dffaff7caff4ffbbf111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,30),(2,35)] 0 40 49 0x8ea229e6f5216f56a9087ab54843cdea42de4c5214f38098af8603f7f9fbde7dff0003223f56290a799837deefc7597f5e000c447cd8a429e6ad211f36290a799314853c98a429e4d5210f37a90b7ab54843c35646221f06fd9ee3e73fefe001888f8af484fcca0262be6ed215f37690af9bd485bc207dfdf7beb7f7f70018127ab54843cc13fb7d2fbdffbbc006223e66c5214f58098afabd485bcdaa421e666860dffbf77d2fe5eb003111f36290a78229e6fd114f36290a79bd485bcdea42de610a79c04c57cd0cc11da6f6fbdfbb6f006223e6f9114f36a908799bb4857cdea42de66ed215f37a90b79bd485bcdea42de18001ff76f7bf5fdf00c88fcccc1bef5eaf89be9ff006223e6f5114f041fed5fdda9ffb00006049e1b1171127860fb97dc3ce5f72fa03221f37a90b7a3b4857ccccc1bff7dcfbd9f8ff406223e6f1114f0c57cdb2629e6f1114f36a90878421e6d9314f36a90879bd485bcc214f3007e9efbef77efed81888f8b54843d5da42be6f5216f36c98a79b14853cd8a429e6d5210f37a90b7993b4857cdea42de6f5216f0d78d888fcd03a421e0dfa3ce2dadfdefb83111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,30),(2,35)] 0 49 60 0x701315f16290a7842be009f842be00a7842be10af89c04c57c9fa021e0d9d94b3defc000003111f16a9087842de6f5216f16290a78ab4847c5aa421e47d014f27880a78aa405bc58a429e2d5210f456a90878348ebfd7713800000c447ce0262be701315f26290a79314853c58a429e0df7aff7ceff000003111f16a90878b54843cd0b2021e60cfbbf77deff800003111f34888a7842de2d5210f16a90878b14853c370ae221f26c98a79364c53c9ea42de4e1211f26a90879364c53c9aa421e4c5214f22a809f9bd485bd5aa421e2c5214f57a90b78b14853c98a429ead1313f417690afa2183492af02002c00000c447c114f0c53c314f26a90878629e6fd010f27080a79bb4857d00bfd7ee6bdef800006223e66f5216f37a90b7abb4857cc98a429e6f5216f0843c210f0c43cc210f06f79ff2e87f280001888f9b64c53d5aa421e4d9314f37a90b7aba4c43cd57a427e660dfebff7de6e500003111f338098af940484fc9ea42de4c5214f33406ffce6bef7bee0001888f9b64c53cc9ea42de4d5210f26290a79aaf484fcc1bff5ee7bdff340006223e10a78429e2d5210f0453d20262beaf5216f37a90b798c05f109f8429e10a7a0429e01cd3777def7df0003111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,30),(2,35)] 0 60 71 0x901315f58098af842be299013f14a809f8421e009f9314853ca0262be2e9013f026e1d7bef00000001888fa88827bdbfff7a0000000cc43c305dfbeffcf40000001911f8027e4f5216f116a9087826fefadf7a0000000c447c58a429e2d5210f26290a7893c4053c9ea42de2c5214f16290a78b54843d60262be0df7bf959440000003111f16a908789d4043d5e2027e4ed013f274809f8b14853d019ff7f8dbd80000006223eb01315f16a9087842de10b7835feffdf7b8000000c447c5aa421e009f8029e660dbfb7f7def0000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,30),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,30),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed30 : checkOwnerSeed 36 30 = true :=
  Free.cover_seed r36 (by decide) top30

set_option maxHeartbeats 0 in
abbrev top31 : Free.Cover 36 (Cert.seedSt 36 31) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,31),(2,35)] 0 0 12 0x2199a80485bc442421e6000001ec55ffbfd7ff111f080000018fb85fcf5c0624de821210f258809f9084843c862429e10000001006007403a0c487cc862429e601216f31890a7980485bc000001dfb3bf3f427e223e8839213f30490af9084843c862429e401216f0053c300000000e6fffebbed913798c4853c442421e10b78000001be73becfdf0c447cd072427e6610878427e1087980485bc210f00000013ceffde59fb888fa1a0e484fc462429e42d013f21080a790c4853cc472427e601216f0843c492423e00000009dd1e9ff17f111f0c57ccc300000000eaf7ef717591379014043c44aa02de100000003f23fd5feafc087c23826024f004fc214f11c909f860000000bd9ffffd6f7026f142416211f11890a78400000000499e5cf2e7121f110908780000001a77acca9b0c447c842029e411014f24e809f88429e249211f00000003eeee5fdbbf888f990c4853c84a023e10879b405bc45a02de431214f0853c472427e221210f11890a788c4853c472427e000000039dee37a697111f11890a788e484fc92a027e221210f110908780000000477feffdf3c447c862429e415013f20280a7842be2431214f0843c215f11c909f80000000377da3fccbc447c010f50090b78029e251014f11c909f90c4853c8e2029e239213f000000002efcddd2fb888f842de2431214f134809f842be000000001dbfbdf7eb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,31),(2,35)] 0 12 23 0x866666601216f30090b7980485bc4db088843cc62429e621210f30090b780039fe3747f2fddefc447ccc3603a223f340490af8824857d096058847cc0242de6631214f085bc000ebfcfabfe57ef76223e66661b01d111f9a80485bc10000003ba6df56fbef812798c4853c215f00013fd4ee7fdffaf7888fa1999824857d01242be601216f080001feb7bbd6b7fade049e180007fffe67de7ffdcc89bc80242de621210f31890a7860000004fd8f6c797f7126f085bc0002dddf3b7627aff6223e86666621210f30853cc0000e5dfbbfe5f6ffe223e6666601216f30090b7980485bcc42421e421210f30490af980485bd122229e00007fad48ffb5f57f111f33330090b7980485bcc81242be601216f30090b78229e000037e7dd77abb7f7111f51090879884843cc1242be601216f30090b798c4853c492423e00001fefcdfd9df77f111f33460909f9980485bcc42421e409215f460909f9884843c213f34288a780000399f77becbdedc447cc862429e409215f40490af8421e601216f3109087980485bc472427e000007efd5ffbf72cb111f433330090b7980485bc214f30490af9900485bc842421e6000001cbcc9fadb7ff111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,31),(2,35)] 0 23 30 0x2d9210f16c98a7ab0484fc9e242be64f9216f20090b79024857c100037fadeeb5bdfeb78127840003dfeddd7fbfdbff026f20490af8429e401216f110908788c4853c462429e239213f01efbf77ceb71bd36b888faba4c43d1592429e2d9210f427c90b78403f1fbfe1d3fc7eff3024f0db088883c80242de621210f31288a780f6dbdbc76feffdfbc447d5b2421ead1313f445749887a06d844441e601216f097088493c80242de409215f31088a78229e249211f31890a7807b17fbf775a3fccfc447d5d2621e8c1213f30d80e888fd1e242be612d0f09279024857cc62429e621210f31890a7980485bcc0242de631214f007f9ef76ef7da723f888fab64843d5a2627e8686601216f080002afd53aab755fae243e12c0d0927860000007fddb73bf7ff126f0857c00daff5bbb6f7befde223ead9210f330c007ffd5f9bf7fafc0644de6809215f20490af9024857c80242de6615114f001fbdb3eef59dfbef888f99986c074447e1000058b162450b162cc08bcc62429e001f7e6fddfdbff7ff111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,31),(2,35)] 0 30 38 0x6f9216f37890af9b64843c9f242de1016f4b7a5352de9000c487cde242be4f9216f27c90b79be485bcdf242de6f9216f0801800cc00220033006247e66421210f30dfebae5a64fd6fbf9888f9861e76ffff1cefe00003226f36490a799be485bd41242be6821210f40490af986ff9ffbe57fef39fec447c309e67df326c0000001911f9be485bc5b2421e4c9214f27c90b786d844441e1bc05112fa13c0510af86f01444be601216f20090b79024857c472427e180000000737fff5ff6c89bc462429e221210f085bc36febedf19df67ef86223e2c9214f16490a793e485bd5e242be185fffefdf57fffbfc0c88fcdf242de6401216f460909f900485bc80242de239213f0ddfbff3caffde5bfb888f8b24853c592429e2b1211f16c908793e485bc2099f4cfa64d33e8001810f86d844441e4f9216f0823468d1a3068d1a306045e1b611110786f80444de64f01442be601216f330490af900485bc210f124908f86f9d77a7647a7fcdfc447c5e242be62c9214f56c9087860ff77fbfdcffe00003221f0c19afcd5e29f35f9806443e1b01d111f900485bc80242de409215f0853cc42421e03f57fefdcdcbfb7ff111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,31),(2,35)] 0 38 47 0x705114f16c90879b24853cdf242de6102d29694b425a52800c087ccdf242de6f9216f56c90879998aa62910b78697dfb1e76eefd000c447c592429e1067fffdf7660000000c49bc562423e6f9216f37890af9be485bcde242be6d9210f37890af9be485bd017ecfe53b9ff7fe006223e6c9214f37e88a79b24853cdca423e6e5211f37890af8429e6f1215f37890af9bc4857cde242be618001efcfb77eddfa00c88bd462621e668849211f086fb757cedd99e801888f9be4453cdf2229e2c9214f27890af9b24853cdb2421e6d9210f17890afa19980ffdcb3f77fcfed00c447c5b2421e66d9210f081ff2ff97b8bfe00006243e6f9216f27890af9be485bcdf242de6f9216f37c90b786d844441e821210f3305febfd6a47fdefa01888f93c4453cc9e242be8f1215f0d6128887cccc37feffcfabff3eee06223e6ed114f36490a7841dcdffebd99bffde03026f0db088883cccd072427e61bff7febcdfd9ff703111f336490a7841fcd7fbddd9bf00003126f37c90b79bc4857c30bfffdf6eeffff7f01911f9be485bcc30001ffbceeffdf79e19137999986bfdf99777becfde0c447cdca229e610a799bc4857ccccd072427e1bff6feed5ffbff2c3111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,31),(2,35)] 0 47 56 0x17890af98b24853c30f6ebaffeedfe00001913791d4047c582427e66813f57fefdddc800003111f0453cdf242de6f9216f27890af98421e668c9314f0843c37bcfddf3bdc400006223e689114f3083fbefebabb7800000604de6f9216f16c9087a164043c992429e4c9214f37890af984f6dbdbc77fec0000c447cd0a229e6f9216f0e0b0888fc992429e66f9216f37890afab64843cd0cc37d83fdfbbed100006223e084fdf39fb760000000c093c592429e2c9214f37c90b78b64843c9e242be4f9216f26c9087a2067d83fbf77fed0000c447c214f56c90878229e10a78429e6f9216f30853d582427e610a784fb5beb776fef0000c447ccf2229e1294f093799e4453cdf242de1057d9dfff27b3c0000c09bcdf242de8f1215f0c2dffed5f9bfffa000644de6f9216f56c9087999868fdcd9f77bcec000c447ccea229e675114f33a88a7ac1484fccea229e66f9216f26c90879364843d592429e183f7a6fddffbf8003111f16c90878b64843c20fce7e77e2bf900001890f993c4857cdf242de66d9210f37c90b79be485bccdb2421e60bfe7d8dd1fdbf4003111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,31),(2,35)] 0 56 71 0x160909f8b24853c942023e481013f27e80a78b74047c5e242be03ff77af5c00000003111f0c24ecf7feb80000000644de489014f0043c582427e13ff7fefcd00000003111f16490a7924404fca0a029e4c9214f0837ff7fcf3b0000000604de4c9214f0d7fbf33eec0000001888f8b64843cc214f316490a7867fdbfbf570000000c447c216f14c809f8a4404fc4992429e2d9210f085bc216f085bc216f085bc582427e1afd75cbcc80000003111f37c90b78b64843cc5b2421e60b7f7defddf0000003111f16490a79224053c912023e4f5014f16c9087842be1bbf7defd9d8000003111f0c2799f7ccbb00000006447eaf9216f16c90879324853c5b2421e2d9210f16490a7a3c4857d5b2421e1b5f5f6f9cec000003111f16490a78b24853c9f242deaf1215f083f5dfbef9b7c000006043e2c9214f0dd7bff3ceff000001888f9a64453c592429e2d9210f16490a7a184043c562423e4ed014f09c16808fc592429e8ad9314f30df3aef4ee8f000001888f9a54453cd2a229e10b78b24853c592429e2f1215f0c3fb2e3febb6700000624de4f9216f282909fa174043d0b2021e705010f26490a79bf4043c9f242de4c9214f17890af9bc4857d592429e6184b3a6289ef000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,31),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,31),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed31 : checkOwnerSeed 36 31 = true :=
  Free.cover_seed r36 (by decide) top31

set_option maxHeartbeats 0 in
abbrev top32 : Free.Cover 36 (Cert.seedSt 36 32) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,32),(2,35)] 0 0 12 0x331129087981485bc47a427e000001dfdbff7bceff111f51a90a799990d4853cc0a42de491011f08000001bf95feefd77e043e405216f00000007ed3ebf77ff888f8421e108790d4853c47a427e00a798421e605216f30290b78421e10b780000017a66fcfb9edc447cc46a429e18000000f76fdfbf6efc88bc4e202de235214f0c0000005f97ff7f97ae44de10af80000007d6fddff2f7c447ccccc46a429ea05216f10690af860000001ed9d9effdf3226f0c0000003fb5bffedbfe047e241111f0690af90d4853c86a429e441314f50690af8884405bc86a429e435214f202809f90d4853d0fa027e180000001e6dffbf35fc09bc49a423e20d215f11a90a788d4853c216f000000014006037613888fa134847cc86a429e23d213f311e909f842be0000000ddbff7bcadf111f21a90a788d4853c85a027e435214f21a90a790d4853c44a421e10b780000001b2efd7bbddc447c46a429e23d213f0053c81a029e225210f21a90a788f484fc47a427e225210f00000001e57e2ff797888f90d4853c812029e18000000072ffeff7f5c89bc8ea029e10af842be00000001dbdf7fcfd3111f11e909f90d4853cc80a027e435214f11290878000000036f3dbfbdbc447c442027e10b788429e26d013f000000002df9bfb7fb888f881485bc47a427e235011f20480a789b404fc44a421e00000000196f7fefeb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,32),(2,35)] 0 12 23 0x1a0429e6a31310f3330290b7981485bcc0a42de6605216f30290b798d4853cc6a429e60d114f000367ed4d773ff17d888fa199981485bcc6a429e80d215f0843c000df7b7b7fe7f4ffe223e68660d215f30690af981485bc30001ffff6cef9ffef9913786000000fd13ef3fea67226f30290b798f484fc0001ffbf97da7fde7e223e66666625210f31290879894843cc4a421e605216f3330290b7981485bc0001fd8d875ebfdede223e6661ad27110f9834857c81a42be635214f300003d6fedffb7a7ff888f99894843c84a421e625210f30290b7981485bc86a429e635214f3129087981485bc0000ffbdb776abd3fe223e68605216f0800002346851a3468d6045e625210f31a90a78229e08a780000ef7f6efded9f7c447cd492627e68c5213f30290b7a31484fc84a421e435214f3000007ef6c7f1ef7ff888f99a924c4fcc2000000b160c58b162181179981485bcc0a42de60d215f30290b78894843cc0a42de625210f0000068f29be3f57ff888f8429e610a78429e10a78427e23d213f0843c114f000003e7edfbb6b37f888f9a8f484fd07a427e6405216f21290879034857c852108053cc1a42be6000002d75bd7778fff111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,32),(2,35)] 0 23 30 0x60262be1b11f111f93f485bc9ba421e501315f27e90b7a9bd0710af86c47c447e405216f20290b7860007fffed95f7ffdf3226f0d88f888fcc1a42be23d213f112908781ffbb53f29f17fbdbc447d0214f16e9087a2bf485bd5fa42de1007aefbf54e7ebbefdc093c20003ff7fcd9fbeff9f893784000001c78b1e3c58f3122f3129087842be625114f11e909f80ffb77676e7dff3f4c447d15ba421e8f5215f08000019808406603306243e225210f31a90a78400000077db5ffeefbf126f00ef7fefedefbb77ff888f998629e6a4c47c427e605216f20290b78429e625210f007c7fefedf1bfb7ff888f99986dc4c441e605216f30290b7981485bcc0a42de405216f31a90a79864453c00fdd7bf32ceffdfde223e6686661800fefff66fedffedcc89bc3001fbf7ee5f9f7efdf9117981485bcc1a42be18001fef8f6de1ffbe3c093d4db898843cc6a429e615114f085bc007ddf2e12f67fdf6e223e6618a79986cc6c449e660d215f0db898883c200002a7d41ea9b54fb890f901485bc214f3129087842be00125fdddbf5736fdf111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,32),(2,35)] 0 30 38 0x193f485bc9ba421e4fd216f327e90b78600effffe59dffffdf3226f40690af840003870e183870e1c3022f080000ffbe37f7c7fee6049e225210f31bff7e6eadebbbf7e9888f8b1484fc59a429e4fd216f08043821c10608600006243e6f5215f31129087901485bc47a427e27fe7fdf9bff7beefb111f16690a7842de6fd216f37e90b78b74843c5ba421e4cd214f27e90b786dc4c441e48f41c42be107fe3effc2dff8fbfec093d11e838857c36e26220f3080003ffda17fb4fff6e049e405216f20290b78894843c216f1a6f576f44df9f77db888f8b74843d1ea42be10af93f485bc5ba421e4fd216f27a90af86dc4c441e1801fefff64fddffeddc89bc20003dfffe9cfbfffff813790d4853c300000077e1ffdfe7eb9137842be367cdfdf53f77fcfdf111f16690a78421e18776bff7f66df80000c89bc9fa42de1040c6063021818c000c087c30f50c9ea083d4327a1912799094843c44a421e623d213f0857c2ff9febbb3fef797be223e64f5215f0c1fddfeffb5ff800006443e183fefdf776bfbf7f00c88fc307ffebff657ffafff1911f89b71310878603bf7efddab7efdfbf222f40690af901485bcc4a421e625210f30290b7842de07fcffdecabf5eef77111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,32),(2,35)] 0 38 46 0x6e9211f38088a79ba4847cdfa42de68f5215f43331b7e7fafe5f6bff001888f9bf485bc216f16690a79b74843cdba421e6fd216f37e90b79bf485bc9ea42be8f5215f37a90af86dc4c441e668634fefe86c3af5fe803111f16e908788ba5b108f842be13e3109279bf485bc9fa42de6dd210f333313bf3d6fedffbfa601888f98ad4847cd9a429e6cd214f0c7b7fd75fb6ffaff00644de6afd216f33331bf77bc7cdf7bfd701888f8bd4857d5fa42de64fd216f0db898883cdfa42de819315f330843c6fddf7afb77efece06223e2ed114f37e90b7823ffa9ffb53ffe00003024f36690a7862bfff5dbdafffd7c03223f37e90b79bf485bcdfa42de1b71311079a864c57cc6f7ddfb5b1fc7fdf06223e6e9114f37e90b79ba4453ccdba421e6dd210f087f9af76bb735eed00624de610b162c583062c58b10c08bcdfa42de6fd216f37e90b79986c47c447e6825210f1bcf7e8e29be3fd7e1888f84377fdfdaca00000003026f0857c5ba421e10a786dc4c441e4f5215f0800ff7c7da78ffdf1c6049e6180003fdfb6fff3ffb8c887ccc47a427e66377edfcedbf76d66e3111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,32),(2,35)] 0 46 56 0x1863dfcf7ffdbf9c00003226f26690a79334853c210f56690a798dff3ff7b2efd00000c447cc31efe73ffedfcf00001913793f485bd0b2021e6fd216f26690a79334853cdfa42de668837feed4fcafc400003111f37e90b78b1484fc5ba421e6fd216f0853c99a429e64cd214f26690a7a201ff977676f7dc0000c447c90a229e64fd216f16e90879334853cc4e262de37febbdfd9df780003111f0853ccdfa42de10a78429e10a7a1985fe37f7f6fcdf0000c447ccfa229e6f5215f27a90af84d8bc04de6fd216f37e90b79bf485bcd06ffdd7bf32defc0006223e679114f384909f99b74843c99a429e6dd210f26e90879bf485bc30effdbfecdffbf80019137863ceff7fec9dfff0003226f37e90b7a0f484fd106f7dcf2e12fe7e0006223e70d114f30857cdea42be6fd216f37e90b7863ddafbdfdbb7e00003226f37e90b79bd4857c317fff9efedfffec001911f9bf485bcd10cc4e64b7bbb7eee60006223e709114f36690a78b34853c5ea42be08ff6bd7ed6bfd80000c093c99a429e6fd216f37e90b79bf485bc36636224f56e90879998dde3d77e2fed67000c447cd9a429e08a799bf485bccdfa42de66627fefadbdbff3fa003111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,32),(2,35)] 0 56 66 0x37e90b78029e47d014f0c6dffdfbfb200000006049e2cd214f16690a78b34853c6f7ddfbdb000000006223e2dd210f57e90b78b74843cca12029e24fd014f30876fbff7db700000006047e2dd210f47e90b78b1484fc673dfa3ca600000006223e1857fefff66c0000000c89bc215f16e90878429e2dd210f27a80a78d5fb7f3f6f0000000c447c5ba421e62dd210f126690a798b74843c374b6221f162909f8dbf9f37d4f0000000c447c215f0857c92a027e891013f0857c4efcffbfb7e0000006223e08de75fbee2c0000000c093c5ba421e2dd210f27a90af8b34853c99a429e4dd210f16e90878b34853d5fa42de35befb0fda78000003111f16690a7842deafd216f16e90878027e4cd214f242808f8b74843c9ea42be2cd214f47a90afaba4c43c69bd5dbd3378000006223e2dd210f15a908f842be4fd216f15a908f8ad4847ce12021e2b5211f0c43c6cd9bfbeb7ec000006223e2cd214f082dedef6f3200000006243e10b78b74843c5ba421e2f5215f047fcdfa7fb7ba00000604de4fd216f23e80a793f485bc9fa42de13c35011f8b74843c9ea42be4e9014f0c79cffffdb3be00000644deafd216f0c7aeeff7f95fc00000644de2f5215f162909f9aba4c43cc292cd988859c000006223e2dd210f34a88a78421e2f5215f27e90b79334853d4b2027e817f8ff5ddbff000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,32),(2,35)] 0 66 71 0xb34853c59a429e495013f178809f8bd4857c27fdffbf9000000006223e2f5215f0043cc45ba421e27eefbdfda00000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,32),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,32),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed32 : checkOwnerSeed 36 32 = true :=
  Free.cover_seed r36 (by decide) top32

set_option maxHeartbeats 0 in
abbrev top33 : Free.Cover 36 (Cert.seedSt 36 33) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,33),(2,35)] 0 0 12 0x6a29210f3420909fa044857c482427e429210f3120909f99e4453c0000024babedffaff6223e66609216f2088087990e4853c83a023e609216f0843c0000016fabbc7f9ff6223e6241213f30490b78023e241213f11c90a798000000fb5fdbbf5fec447cc482427e6241213f120909f890484fc49202de489011f20e908f90e4853c81242de18000000bf1fffbf6f7c09bc452421e241213f085bccda229e66d114f0000000e2bbe1dada1888f9094c00000037af7effebde049e425013f11490878944847c92a029e251211f11490878944847c452421e229210f33488a780000007f5ebb3e770c447c472429e421014f212808f9074847c912029e439214f120909fa82485bc0000001fadbd7abdf6223e239214f21c90a7927404fc472429e251211f0c000000000abe55f2a6243e0000000757f6ffdd7b111f0857c014f0857c215f11c90a788e4853c00000007affdf7a776223e229210f0053c452421e489010f120909f88a4843c452421e00000001d7fcdfdecb111f120909f842de411014f20a809f8021e18000000015dfeee7f3c88fc482427e00000000d7acff9feb111f11c90a7888404fc84a023e411013f0053cc4a2423e239214f085bc452421e0000000017f63fdce3111f11c90a79044043c82a027e40d013f21c90a791e4053c472429e00000000175ebddbfb111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,33),(2,35)] 0 12 22 0x219a1860001eff7d7f35fff03226f0800068d1a2468d1a346045e1b8151107982485bcc2242be609216f30890af840000016ec5b776dbbb123f41490879800177a5d4778ff5fec447d0ccd0c1242de609216f314908798a4843c82242be639214f30288a780007b8ff55fafd5fec447cd462621e180007f69f5fff6f200c89bcd02242be629210f311490879844857c0003db772ffdbfbfe6223e66a31310f350490b79844857cc1242de611215f331c90a788a4843c0001ee6faefcdd9ff6223e6a29210f3330890af98600007dfbd7efd7bf7f222f3149087982485bcc1242de639214f200003ddd6bdf6bcdbd888f99a32484fcc52421e8c9213f21c90a790a4843d192427e409216f31490878229e08a78229e00003fbd477af95deb111f3321c90a7849c2c047e439214f11898000001941eb3203d6c883cd12229e639214f00000f5fabff3eedfd888f99910484fcccc1242de229210f0453c00001f5faf7dfd9fe6223e6a41213f41c90a79844857d02242be439214f21c90a790e4853cc2242be609216f08f0b849bc00000b7b0efdfabdf6223ea41213f3320890af9094047c20000016ec9bb76cddb811788a4843ccfa229e000003bad7eeef9ffb111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,33),(2,35)] 0 22 30 0x1940485bc36442223f327c90af9844857d192427e611215f120909f890484fc472429e07fdf3bbd77efbd3fb111f3345709087999986c884447e66241213f31490879894453c00fbfb3d8f7dffbeb6223e666664f9215f08039dfbf3af3e77efce049e609216f0c003ffdffafbb7ffbfe443e18003d17ff5a2bfff45c483cc72429e08000007ae5b75df7ebc093cc42229e01fce5bfd78cff9ffb111f333330d910888fcc2242be609216f426442213f20890af902485bc30001fef3ebf7dde7f7913798229e639214f085bc452421e007d5f3f17e63fdceb111f16890a799999844857cc1242de18003febfe5fdbd7fdbc89bcc52421e409216f08000003bdadedef2f7e243e619114f3002abfdfebab5eedfd888f999a044857c42242be629210f20490b798a4843cc52421e609216f10a88a7800f3feff1feb4f6fec447ccccc2242be609216f50490b7998a4843ccc1242de241213f114908780077fafc1ff3df57ec447d0ccd10dc0a8843ccc1242de180007bfff5fcb7fffbc89bcc52421e609216f04000003d72df8efbf5e049e6000cbb9bd7eecbdffb111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,33),(2,35)] 0 30 37 0x8bb5d108f8b84843c5c2421e8f9215f0dc0a8883ca0242de11fed3ffda5ffb4ffc0c093c3702a220f346442213f52702a210f33120909f9bdf7fc9657dbff5fec447d5f242be2d1214f16890a78b84843c5c2421e501216f0cbfffdffd8ffff7ffc6447e409216f20490b788a4843c472429e667adffbec7f6efdffb111f1709087863bb5ffbfd36fc00003226f28090b7940485bc101e77efce9df9dfbf381279044857c30007fffee9df7ffdf3913788a4843cc5a0e8853c81242de229210f11c90a788a4843c452421e18000000004effffef8c89bc5ffbfb7fa75d9f3f86223e2e1210f17090878ae4847d05dae8847cc36442223f328090b7840fbff1f7d43effc7df024f20490b7902485bc852421e811215f20490b7890484fcc1242de0dd5ff1fd4debd5ffb111f58098afa10484fc9f242be501315f537c12215f0c00fdfbf7adcfbf7efe445e18001ffef748bbfdef9c89bcc72429e251211f0c000000002ddbf7edf6447e0ffdef3f56f6ffddfb111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,33),(2,35)] 0 37 44 0x1be4453cdf2229e10af940485bce0242de6e1210f2709087940485bc5f242be87d316f51898879a28c4c43ccc5de3ed3fafdd7f2006223e2f5114f37090879b44853cdf242be501216f0cbbfddd5eaeff777006447e8f9215f38090b7a1860000fdebd7efdfbe03222f33337fe3dd56bdf6fcd01888f98b84843cde2229e701216f38090b799c0485bd1f242be701216f38090b79a3815108786000ffef7d7febffd03221f3341490878944847cdbbaff6a8ef5faba06223e2d1214f328090b79be4857cdf242be819315f333337feff5dabff3eedc1888f8b44853cda2429e2f9215f36890a7940485bc9f242be8f9215f0d910888fccccdfd9df5baf7dff9f86223e2e1210f28090b798a3e0910afa0be0910af99044857cc30000002c48b162c581911799890484fccdffbff7d8fb5bfb486223e2d1214f16890a78b44853c215f16890a78b44853c210f087deafadeabd580000624de18fbd5f4bd57abeb600c49bd1f242be701216f20890af9044857c300007efdabf7e7dfb9911790e4853c452421e6269ffba57eeef9ff3111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,33),(2,35)] 0 44 53 0x229e10a799c0485bc214f0853c214f37c90af8429e6886dfca5bfd7acf80003111f338090b79c0485bce0242de4d1214f08fbfebf7f8feff80006049e6f9215f38090b7ab84843ccd4f202de6f7d5f3f17f63c0003111f33e88a799f4453ccfa229e701216f37c90af9c3484fc9a2429eae1210f343333eab7dfebaf5e0001888f99c0485bcdf242be68f9215f433337fe7bdfe3ff698001888f9b44853c5c2421e701216f087cebe7df2ef8000006243e66701216f43327dafddbebff1fc001888f8229e6f9215f37c90af9c0485bce0242de6e1210f37090879c0485bcd0300007efdebf7efc0019117999bff2e66f5fbb2f000c447ce0a229e6ed211f376908f9b84843cdc2421e6e1210f38090b7845dfeeef757bbfdc003021f08a3468d1a2468d18006045e6e1210f38090b7a3e4857ccd0df6bbd2ea3bd7f8006223e701114f08ffc3fe3fa1ff800006243e8f9215f3709087867fdffe3fd7ffbff003221f38090b79c0485bcd0cdffbdc7faafdfea006223e66e1210f0843cda2429e6d1214f084140a0200050280006047e701216f47c90af86c884447e66fd9edbb97feffd803111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,33),(2,35)] 0 53 62 0x44f667b33d000000003121f17090878b84843c8da027e00a79344853c5c2421e2c9213f37beff92eaf8000001888f86ed74443e2d1214f0844022011008000000621dbcefe75738000003031f227e66014f26890a7ac0485bcccf7bff6fabb0000006223e2a1114f15c908f8ae4847c5c2421e2e1210f38680878ae4847cccf1bff7dafe8000006223e69d114f085bc572423e2d1214f17c90af867fedfe7cd7fa000003026f26890a78be4857c9f242be13f3b011f9204047c33fe7ff9eebdf000001813793c4053c9f242be701216f58090b78be4857c592427e4d9314f446890a7999af0558d5414000000c447c5c2421e630d94427e501216f26890a78200d7ffffd1bf000003026f357090879bfd7f6ff5eb800000c447c210f0843c210f4176ba211f309f1c808fcc210f0843cd0dba3fe3fadbd000006223e491114f286909f9344853c9a2429e701216f46890a7ab64c53cdffbde7eafed800006223e08a78229e2e1210f328090b7870d94447e66fd010f313fe79ddebff700001888f9a24453c216f34488a7867fdd7effd7ff800003221f28090b79c0485bc9c2421e4d1214f38090b79be4857cdf242be86669fd799b93bee00003111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,33),(2,35)] 0 62 71 0x47c90af98aa404fc93a029e2e1210f0043c31ffebfffc00000000181278029e20087843ddfefbbd000000003024f170908783f06bcfd400000000c447c327eb3f59ea00000001910f9244053c014f24480a7893d404fc5f242beb01216f27fe3ddd6a00000001888f8b84843c5c2421e281010f26890a799c0485bc5a2429e2d1214f36eebfdea300000001888f8b44853cc9da023e4fd014f16890a799ff7fafd5c0000000c447c5a2429e2e1210f14c809f842de24f5013f26890a79afb3bebf5e0000000c447c33627faffe80000000189378b84843c5c2421e8f9215f17090879344853c8ea027e2e1210f1709087ac0485bcc37bf57fa980000006223e2d1214f16890a78b44853c5a2429e2d1214f0843c922029e2c1016f0857c5a2429e6269ffbad7e0000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,33),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,33),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed33 : checkOwnerSeed 36 33 = true :=
  Free.cover_seed r36 (by decide) top33

set_option maxHeartbeats 0 in
abbrev top34 : Free.Cover 36 (Cert.seedSt 36 34) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,34),(2,35)] 0 0 11 0x855211f30690b7983485bcc1a42de43d214f248808f90f4853c45a421e675114f0000003f62deffd7db888f9a0f4853c87a429e22d210f12c80b79804043c214f11e90a7a034c000000b59fbfff6bbe04de82d210f12a908f8854857c215f10a90af86000000004bf7ffd7e7120f33888a780000019f3f27f488cc447c48a427e6255211f20c80a790f4853d45a421e255211f12a908f8954847c000000739be3fd77ee223e6615215f123e809f9054857c210f11e90a780000003f3ff3fa77dc447cc47a429e180000003e3ff75ffbac88fc47a60000000fcbfbfd7ed7226f1169087842be815215f30690b786000000004ffff79ed7226f116908780000001f3df7fcf90c447c215f0857c215f20880a7842be475013f11e90a780000001f27d7eefddc447d41a42de419013f11690879214053cc42a42be00000003cefdfabfb7111f0c000000019dbffdff8644de245213f085bd42a42be10000000062ff77fbb7c087c014f085bc216f30000000042fe7fdf6b888f9889e404fcc90a021e10af88b4843c000000019ffbde5ece223e23d214f11e90a78029e401213f20690b784000000004df7efbf77021f0843c8da029e60d216f0000000027eedacdf9888f88f4853c442027e008791d404fc48a427e245213f0c000000001bfebfffa644de000000000fb5ffbcf3111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,34),(2,35)] 0 11 21 0xc0003f6ef9fbf7ee006445e815215f30690b7840003d7ffcaffbf5fff024f3169087983485bcc2a42be62d210f30690b7842de08a78000ffdee3bf4eef75c447cc50262de180007f77f3ffd7fe00c887ccc1a42de82d210f31690879054857c82a42be622d210f0000fdaee7aeef1ffb888f9999a054857cc2a42be62d210f30690b79860000f5ff4fff6bfedf226f334a88a788b4843c80001f6371d7adf7b6e223e662d210f30690b7983485bc214f11690879a44453c0000feff9f9beb7fee223e683d214f0c00007eff9dbff5ffbe44de100000ffdb3df7efb7fc09bc87a429e1800000dff3effce7fec88fc215f0453c114f00001fbee7eefd9fb9888fa18429e10a790b4843c85a421e10a798229e00001f7bc3f8fdbff7111f330690b7983485bcc7a429e42d210f21e90a7903485bc45a421ea2d210f12a908f9a14453c00001efd1fdacd77ee223e66660d216f30a90af983485bcc1a42de60d216f516908790f4853d45a421e615215f116908788b4843c00000a7e17e2fe7b6e223e6642d210f30690b79800000dff3ff7beefdc447d0aa423e1087a054857c210f30843c48a427e0000017fcffdfd1ff3111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,34),(2,35)] 0 21 28 0x66661b323111f998b4843cc5a421e660d216f0857c45a421e01f3fd77cfddef2f77111f57290879a204c5bcc3007fefffe7e7fbfffd911f903485bc200018fbc65e3cf1f79890f903485bcc1a42de12d0f09278421e63d214f30e88a79874453c01f6fe7f9f9b6b37e6223e666815215f30a90af86001ddffecff577ffbb223f08000007ff9f4fff7e9e241e60d216f316908784000000004fd6feb7f7121f0039ffbfc7daffde7b888f9a8ba531887986d47c449e6615215f0c007ffbff97f6fff7fe443e415215f30a90af98f4853cc5a421e18000000012fcfffdf9c483c0065feee97e3fe7fee223eae5210f433446646213f30a90af86001ffdfecffd7ffbe3221f30a90af8854857c2000ffe7fe73eff9fff811f86000ffdffcffc7ffbff221f20690b7983485bcc7a429e10b798006aede91bf3eefb5c447d0d462621e60d216f0c001bf7ef9fb97efdfe445e62d210f21e90a78421e10af98002fbdff3bf3f67ddc447d59a427e66abd211f3316908798b4843c35e22221f30690b78429e62d210f0857cc12229e00017f77cfdd4dbf77111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,34),(2,35)] 0 28 33 0x2e5210f328290b79941485bd42a42be40d216f21e90a79054857c210f11e90a787fefbdbf2ff3fa7fdc447c59a427e10a79394843cd60a42de505216f080febf3fd1a7fafcff6049e18007d7ffe37f75fffac88fc3000003d7a67cbfaf7d893788b4843c215f40a90af983485bc30000000026fffbcfeb913788b4843c3ff6eecf9afbfe7e86223eb01315f26c98a79bf4857c307ffeaffe57ffae001911f941485bd5fa42be505216f0dc8b8883c37e16225f20690b784001b9bdccee4f737bb121f20690b786000003fdcefef7bf7b223f11e90a781fefb0ff23d7eeffdc447d5fa42be8fd215f437e16215f53722e210f320690b7840007bdffcf7f7bffbf026f3116908781feffdfe3db1feffdc447cd10d0a62de88fd215f30804f727b91d49ee4f46043e1b323111f983485bc301ffefffe6dffbfffd911f86001fdbffcdbdf6fffb223f08001cece7073939d9ce243e62d210f30690b7842de602fbbe5c85bcffbed7111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,34),(2,35)] 0 33 40 0x5fa42be2e5210f15e908f9941485bc5fa42be1b917110786001fdfddcfedf7f7c3223f20a90afa33484fcc48a427e815215f2fddff36e7fe79dbe1888f986ffbbfdfecfff000003221f09870e1c3810e1c00006045e4e5210f2729087941485bca0a42de1bf0b112fa23f0b10af863efdfbf6cbdfbf7ee3222f20690b7903485bc3722e220f425e22211f122909f891484fc48a427edffbb53e0bf17fbda3111f17290878b54853ca0a42de49119c427e2fd215f32169087903485bc48a427e9ff9ff7f4ffdefbbf3111f172908787119c447e10af84fffbbff78ff7000003026f28290b7941485bc9ca421e1afbff7dfe3effdf400c88fc82a42be815215f1169087988b4843d3bf3d6ff1ffbfa7fe6223e2e5210f38290b7a394843cca0a42de4e5210f116e6233afeff7fe1fdfef00191379863fffdffbc7fff7ff83223f58290b78a3f0b10af8854857c81a42de100000cc00060033001c08fc81a42dea2d210f0c000000008fbfdd8e6e44be5e7bf479c5f1febff7111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,34),(2,35)] 0 40 48 0x709114f38290b799c1485bcdca421e705216f557432310f336fddf6bfe77efec001888f9c14453cc215f37e90af9bf4857cdaa429e1858a162c50b1600000c88bcdaa429e6e5210f0debfbfcff97f7fbc00644de505216f30d7958887d462621e6669cc97e77cfddcda003111f337e90af84fde3ef3f49fb800003121f37e90af9c1485bc207ff6abfe55ffda80181279999b7fcffdee3bf5eec00c447cdfa229e6e5210f36a90a79c1485bca0a42de6ae45c421e705216f09fddfff3b9ff77ff006049e6a31310f3522909fb7fe5dcd73ff6dee00c447ce0a42de10b79b54853cdca421e6e5210f38290b7941485bd1fa42be6fd215f0dc8b8883ccd0da7f7f6371d7aff7806223e2f5114f338290b78421e6d5214f38290b786cc8c447e66685fe3ff6fcfcdfdbe03111f37888a79bc4453c215f36a90a79b94843ce0a42de6fd215f31722e210f0c01fbf7ef9fbf7efc06445e419315f422909fa064c57db3e6feeb9fbbfe7e06223e2d5214f172908784fff97ffbcff2800003026f36a90a786bffbdf79cffef7f003223f38290b79c1485bc83262be415215f0c001bf7e79fbd7efd06445e6defbbf7bc3f8ffbf83111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,34),(2,35)] 0 48 58 0x34c88a78421e6108798421e669ff3ef6fcffc000003111f34a88a78b3484fcd2a229e10a79354853cce0a021e4d5214f48098afab94843c3ff6eecf9efb000006223e1b77f7bfef200000000c483cd22229e6fd215f37e90af9354853c9aa429e6fd215f38290b79bf4857ce0a42de68d7f9ec3fc9f5c00003111f0453c5ca421e4e5210f37e90afab94843c314f336ffd7fbde776b00001888f8229e08a798b94843c214f27290878b94843c214f08e4f627b91dc9e00006043e13468d1a3428d180000c08bce0a42deacd213f446f7d9f2e42fe780001888f91b54853c210f17e90af9c1485bc9aa429e13a31011f9997fcef5df3ff7a0000c447d4453dffbeff9800000006427e10af9b94843c214f272908793f4857d08a427e686ddfb5f3fcfddb40003111f38a88a79c1485bcdaa429e705216f347e90afab94843ccdb7e7deff1f6bfc0006223e6d5214f338290b79bf4857cdfa42be61af2b110f9b7fef9dff1df7f8000c447cdaa429e10b79c1485bce0a42de2e5210f37290879b94843cdca421e6e5210f0dff7ff3fd9ffeff0006443e6e5210f37e90af8b94843cd5ca421e6d37abb7a46fcfb8003111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,34),(2,35)] 0 58 68 0x16a90a78b94843c210f24e809f93e404fcbfc7feff9800000006223e2e5210f47e90af842be4a1013f24e809f9284047ca02029e2e5210f64f9bfbee700000001888f8b54853c216f24e809f945404fc9f2027e10b7842de10b7b5beefdef0c0000000c447c349ffedffe600000001911fa3f4857c5aa429e2e5210f16a90a79254053c922027e515013f47e90af9354853c5ca421e705216f0c57d97165cfd9d00000006223e61bc5f110f84e5cf9f3e4cc0000003022f1278808f9444043c9aa429e10af842be2cd213f6efdda9f85e0000001888f8b94843c5aa429e2e5210f24880a791c404fd3df3feff9fc0000006223e2a9114f0e233888fc215f09fef77ffe8fe0000006049e505216f43680879354853ce22021e9d79eb7fcff0000003111f35288a78b54853ca2a027e2bd211f09f75fbefd97e0000006043e2bd211f38290b78b3484fcdbf775efd8b70000006223e2d5214f35088a78c14dafbdffbb980000000624de6fd215f0dfbbfe7ff978000000604de2e5210f28290b78421e1bff4ffaf73f9000000c09bc5ca421e13706db8761c3000000c08fd622427e4d5214f27e90af86bfdbbf7f4ff4000003026f28290b7ab94843c5ca421e8e9310f306c0a73367e6000001888f9a74453ce0a42de6fd215f343480879354853d05e2f8847cc24a952a54a15200000181179c1485bc59a427e668de6bf479cdf0000003111f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,34),(2,35)] 0 68 71 0xc45ca421e26505216f0de2f8887cbff7e6ee8000000006223e705216f085bc59a427e2cd213f26a90a78021e505216f178809f8b3484fc5ca421e93fbfb1b8800000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,34),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,34),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed34 : checkOwnerSeed 36 34 = true :=
  Free.cover_seed r36 (by decide) top34

set_option maxHeartbeats 0 in
abbrev top36 : Free.Cover 36 (Cert.seedSt 36 36) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,36),(2,35)] 0 0 13 0x66835210f25c809f918d0518879874857c20000000046fbb7ddad890f8000006fe5ddffaff6c447cd08a429e615216f22290a7985485bcc2a42de445214f0d508808fc88a429e445214f22290a79294043c82a42de18000005fa3effeb776c09bc82a42de245214f12290a799e4453ccf2229e000001d78c662c5ad3111f41a908788d4843c48a429e6108f988d4843c46a421e0000007d97f5feeedb111f30a90b798029e6235210f0000003fcdfbfb7bed888f99074857c82a42de415216f12290a788d4843ccda229e0000003f9ff71efbd3111f0857c215f11a9087842be2489014f0857c30000000083d4327a8591278914853c0000003f372bf9fba6223e615216f11a908790b404fc842027e485014f331a908780000003e3adffbfb4c447c49a427e235210f085bc46a421e10b7991f4053c216f11a90878000000147f9feadd6c447c832029e235210f204909f9874857c48a429e235210f00000001cff9ef7fc9888f9114853c46a421e10a79074857c46a421e489010f00000000cefbfa6fed888f8914853c43a42be6245214f123e809f89d404fc8e2029e235210f0000000049f8ff5be5888f985485bc442027e2485014f11a90878914853c216f0c0000000036fff7fea644de000000001df77efc53111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,36),(2,35)] 0 13 22 0x199985485bc30003eafecdbb95fdb991379874857cc2a42de615216f32290a784000000079fbf7efd7b122f30003ee7fcff32f7ead888f999874857cc2a42de615216f30a90b784b054047e615216f30e90af98d4843cc8a429e615216f085bcc2a42de0003ddf917d3bef35b111f340e90af985485bcc2a42de445214f30a90b790d4843c46a421e645214f30a90b7980007f7de6fca5b7f6c447cd15a2627e6695214f0e90af90d4843c83a42be615216f30a90b78429e635210f34a88a79a54453cd2a229e615216f00006e6fcefb837fc1888f999985485bc200002f7f4bfbdbdefd810f8429e1800003f6e7fdfdaddec89bc114f0853c0000e3f73fefe5efb6223ea35210f330a90b79114853cc2a42de1000003dfe5bfe6bffac09bc83a42be245214f12290a788d4843c114f00001edfcfdbf547e5888fa8d4843d06a421e6615216f0c00002ffb2fff5bf6f644dea35210f32290a7985485bcc2a42de18000038fa7fef71f5ec89bcc00003aee27aff1ffb6223e66615216f20e90af8421e235210f32290a7864c14447e245214f000002ffcefbff2ecd888f98421e61d215f33a80b79074857c210f0c00000fdf3fefbcf7d6447e108784000000058f6f7b7b5b121f34088a7864c14447e000005f79f76de7d1b111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,36),(2,35)] 0 22 30 0x1999874857cc2a42de415216f30e90af8914853c452229e07efddff9f73deffd3111f3356a909f99a0f4847c3a42be61d215f0dd8d8883c214f30e90af98d4843cc4a229e1000000006767d7fff6c49bc069fbbef3b6fe9bfb6223e8a49313f330a90b7a074857ccc3a42be415216f32290a79914853cc6a421e221114f00f7deffc9e8ff5bed888f9999874857c3003ffbffcff2fff7fd910f905485bcc8a429e645214f0800001ff73b5f7deff624de245214f30e88a7803bff3fe7b9babff2c447cccccc2a42de1801ffdffa7fd7ffbf8c887c3003fbfff8ffbeffff1911f84003870e183870e1c3b022f20a90b79914853cc6a421e25920000002f4f7b7bdbdd890f8914853c00dff2f83f2ff5efb6223e66681bb1b1107985485bccc2a229e235210f30a88a7800bf97fe7fcdfbf66c447cccd46a421e18007dfffe7fd77fffac88fc83a42be1800003cfe7ff779fdec89bc210f42290a79844453c114f330888a78003eb7fe7fd3f9f42c447cccc2a42de615216f080001760b304d82ec16243e81d215f094838493c4ba423e6000bfdfb9fd2feefdb111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,36),(2,35)] 0 30 38 0x2ed210f26e90a79414857ca1a42de50d216f48290af86ec6c441e415216f0c009efffe3f2dfffee644de41d215f0cb8a8887effdfe37e2eeffdffa6223e2dd214f16a909f8b5484fc210f28290afa13484fca0a42be18fffdfffe2fff7fffac88fcc214f311a90878fd3df7fe2fdfdbff6c447c5aa427e2dd214f58690b7abb4843ca1a42de10a79374853ca1a42de4ed210f0cfffffbeb2ffff7800604de111a3468d003468d000c08bcc83a42be415216f20a90b7905485bc46a421e21d215f33b2967fcbfb8f7fe9888f8b74853c212e2971488a5000001890f843f7fedfe1affdbc003026f20e90af8601ff7fff9bdfdfffeb223f40e90af905485bc82a42de41d215f0c000000020750c9ea16449e245214f1fd7feffcdcafe7fe9888f98bb4843cd42a42dea15216f50a90b79874857c82a42de61d215f30e90af8914853c3fdf7bfe29efdd7fb6223e666505215f0c14327a860d50c98006449e61b723112791b527109f86ec6c441e415216f30e90af9874857cc20000001c0870e1c385811798d4843c46a421e0defe56d1ee7fab7db111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,36),(2,35)] 0 38 44 0x6f9114f07cfdf79bb2f3c000006049e6ed210f0bfffdf9bf3ffbf3800604de1bfffdfb7e7fff7f800c88fd20a42be6666677fefdcdf9df716fc03111f37a88a79bd4453cdba429e6505215f38690b79414857ce1a42de1801fddfbe6fdf77f80c88fcd49a427e77ecff1eb9ff7faf603111f118cd6213f16e90a7842be6dd214f37690878421e0fdf1ffbc27f7800000c093ca1a42de17f6fcfede1fdbe0000c093c33f59facbc67eb3e001910f99074857c83a42be66624d213f339b875efbcf5aff1381888f8bb4843c216f38690b78b74853c58a423e6ed210f36e90a785a5bd2de90f4b7a4003121f0dd8d8883d61a42de1b7231127865fffd7f997ffaffb03226f44821e215f0da93888fcc2a42de415216f22098a7d33aff5cc4f5febfe0c447cca1a42de50d216f28690b7943485bcc82a42de41d215f20a90b78421e24d213f12290a7893484feffde6bfb3beffcbb06223e2dd214f17690878b74853c5ba429eb0d216f28690b798429e705215f0dd8d8883d03a42be1800ef7ffa7ddeffff8c09bc83a42be415216f0c00001fdd3fefbdf7c6447e10878914853c2000000000870e1c3818117985485bc49a427e3b4dfdf69f76de7d03111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,36),(2,35)] 0 44 53 0x6c974241e164fb27d926c9800000c487c3edff5effcbfebc000191379c3485bd20a42be6677fefbdff93f1f80003111f16a909f9b74853c216f36e90a787d7e7dbff8fee000003226f0ebffb987d3ff7b8000644de1bfbff5ffe3ff7f0000c887ccccb7dfbbff1fcef80006223e6705215f38690b79c14857cce1a42de70d216f37690879bb4843d5d2621e6877befe97c1f97fa0003111f38888a79856d67b6f39b70000003123f28290af9414857c37c5e221f4333fb7f2ffcffbbf0001888f9c34453ce1a229e705215f38690b79c14857c37636220f14098b79a124c4fcedfdf53ff3fedfc0006223e15deeef776000000000c487ce0a42be6dd214f38690b798a04c5bcd492627f7febfdfb9fd3fec003111f17690879842de705114f38690b791c13708a79b74853cdda421e50d216f38690b7a414857d0d46a421e8647ebccff9df7f0e003111f18088a79bb4843cce0a42be6ed210f338290afac3485bc61a42de70d216f0c039efeff3f3dffe00644de6697debdd7917d3fef003111f38290af9bb4843ce1a42de505215f38690b79999a28d4843d462621e77feffdb79bf296d803111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,36),(2,35)] 0 53 62 0xd52229e6a9114f16e90a7ac3485bca1a42de108787fb4bffbf9790000003026f47690878429e0ffdbdfff63fc000000c093c5da421e1feddf3f7e7dc000000c88bc28686023f10efefbfbf53fe000000604de46d013f27c80a7843468d1a30680000003022f26e90a799cd814264e7cc000000c447c2bfd6ffeb4800000001891f9c3485bd5da421e4dd214f27690879c3485bc9ba429e113264c992264000000c08bc5aa427e77daefc7d97f0000003111f0843c542229eb0d216f0843ca0a42be10878c14857c210f31fa7beffcdfa000001888f9a74453c93a229e2ed210f38690b7943485bc214f26e90a7943485bd0da021e6a5016f09f9d808fcececa59ff3fec000006223e70d216f16e90a787fee7f7ff9ffc000003221f0e5ca972e50b96000006045e705215f356a909f99dfe9ff7fe6e5400000c447cc9ba429e4dd214f38690b78bb4843ccceffd7fbf93f2f000006223e608a78429e10a793b4843cd8a02de70d216f0853c214f084fdda421e677dede56d1fe7c00003111f38690b78bb4843cc9ba429e66673feeddff9ff3c00003111f217690879c3485bcd12229e689114f38690b79c6484fca0a42be70d216f1769087a13484fd5da421e734f5df79df7f00003111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,36),(2,35)] 0 62 71 0x17690878ae404fcc93a027e4dd214f316a909f8b5484fce1a42de7debddf90000000003111f0043ca02027e2dd214fbff7fefbc800000001888f8b74853c93a029e505215f16c80b793f404fc5e2027f3fefdcdf9800000003111f16e90a78b14847c942029e6210b79424053c216faf67f8fdce00000001888f98b14847c5da421e17b73fb9fc480000000c087c2749e024f27a809f8bb4843c5ba429f6eaffdaf8e00000003111f1769087842de10af8b74853c58a423e0087842be509014f27c809f8b74853c5ba429e11c7bff77e4c0000000c09bc215fa275febb8980000001888f98b74853ca1a42de515013f27c808f99defbcd7fe760000000c447c562229e2ed210f16e90a78b74853c5ba429e2dd214f30853d5da421e2dd214f31ca6fefbcfa0000001888f9ab4453c58a423e22c5211f38c80878b14847c58a423e77eeff1bf9760000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,36),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,36),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed36 : checkOwnerSeed 36 36 = true :=
  Free.cover_seed r36 (by decide) top36

set_option maxHeartbeats 0 in
abbrev top37 : Free.Cover 36 (Cert.seedSt 36 37) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,37),(2,35)] 0 0 13 0x14a2427e6a39210f3128909f88e4843c3280e223f0ca03888fc3280e223f25c809f840000037d5fbeff9f73023f3068087906485bc10000017e0ffffedc9981378924853c492429e24501c427e08000000097ff7fef6cc09bc000004901e5fea1f66223e6449214f22490a78029e19407111f8924853c4c2423e239210f000000f7af77f6cbd9888fa0e4843c492429ea19216f12490a79084857ccc200000064899326449981178984847c472421e000000da5daffccfb3111f22490a7906485bc83242de249214f12490a7a084857c492429e239210f0000003faff76e1bd9888f9064043ccc472421e0000003f5f6ffdfbb3111f3080000000c866c336186243e42d014f21280a78029e419216f22490a78a0404fc44242be6251213f00000007a757f8fac9888f88e4843c84a023e6821215f085bc472421e10b780000003d7fbbf7f04c447cc3242dea19216f12490a788e4843c84a027e10000000197dff77f5cc09bc532021e239210f3000000020ef7eebf99888f9064043c492429e249214f22490a788e4843c472421e261011f00000001af97aeefd9888f8904047cc014f24480a789e404fc492429e251213f300000000afb7f6bb89888f9074053cc44242be000000005feffdffa3111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,37),(2,35)] 0 13 23 0x6866619216f30c90b79084857c30007a77d2be15f4ef9910f8400001afe57f6bdb5f3121f0843cc1a229e60d114f31c908780029efdd73bbf3fc8c447cccccc72421e621215f0800077fbabddeeeff66043e619216f31c908784000000030ffd7febb3121f00017cffaf679effd9888f9a36484fcccc3242de8d9213f0c0007ffbe33ff7f7ce644de439210f322490a79924853cc3242de69d114f30000fc7caeb5cef7d9888fa1986485bcc3242deac9016f21c908799884857c4c2423e619216f32490a780007ebfd65bf753ecc447cc214f31090af9884857c214f0853c0001f7febf9fdbfd66223e8a39210f22490a79124853cc4242be1800003fed7ffd57dbcc89bcc3242de600007bbf5fa7f5f7b3111f430800007feabf5ff2ffc6043e421215f206909f8600001eff1ffdf9ff73026f30c90b78229e249214f0453c000073febfdb736f26223e86a39210f528909f894484fc472421e449214f11c9087a11407109f906485bc216f0800000006bfe7bb7f6624de00001bd10fef5dfeb3111f330c90b78421e10878600000fb75feffe6ef3226f0843c3000007fdafffae7b7991379a14453c000017fc9bdbf9ff66223e849d011f206809f986485bc472421e619216f11c90878924853d102229e000003ff5fefad39b3111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,37),(2,35)] 0 23 31 0x666666619216f30c90b7a084857cc3242de1803dbdff51bb7bfeb0c09bc30000f1f6ae3ecfc7d989279924853cc72421e60bdffa5c1cefdd7fb3111f57090a786e094449e619216f31090af9884857c84242be639210f31c90878984847cc52229e07dffbfb5f2f5ddfb3111f33330db14888fcc3242de6639210f32490a798e4843cc92429e239210f3128909f80f7be6fd7cbfb5dc4c447cccccc3242de619216f31090af986485bcc72421e621215f12490a78077eebf5770ff7fecc447d15b2427e6688421215f31090af9924853c472421e10af9924853cc3a229e239210f30e88a79874453c01adb77eb79ff3f026223ead9213f347498879999e4c5bc3003ffff62efbffee619137a86485bcc4242be621215f0c00fafffe9fc5fffda644de639210f31c908788e4843c00bbe5b89f4febff66223e666619216f0c006fff6ebfd7fedde644de1800007cdd7e6ff737cc48fcc92429e62d211f000ffdbf8ff5feffd1888f9a36484fd472421ea39210f08003dfeaebfd1f7faa6049e649214f30c90b7986485bccc22229e000bfbbf5fedfd7b93111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,37),(2,35)] 0 31 39 0x18b84853ce2242de4e1214f28890b7906485bc872421e419216f11c9087986485bc472421e249214f31090afbd77feff97fbeb6e68c447c26f7ffd7e80000000018137ac4485bd21242be10af8bc4843ce2242de2f1210f28890b7944485bc3783a220f28890b7906485bc83242de10a786501c447e249214f12490a788e4843c4d97f7de3ddfdb6f66223e2e1214f27090a784de77fbce4f79df8003024f28890b7a86485bc83242de419216f22490a79124853d04242be249214f11c9087bef7fedfd3fbb70fecc447c216f16c909f8c24857ca1242be419216f3311c90878bf7feffd5dbff7fecc447d1e2421e62f1210f33328490af8602ffffee59bfffdcf3226f20c90b790e4843c83242de639210f12490a788e4843c216f30c90b79884857c77a773feb75bf3cd26223e2d9213f316c909fa384853c20d1a346880a30000018117986083d625058cca08003220f321090af9084857ccc4242be239210f11c908788e4843c43242de16c3fbbf5deefdfc13111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,37),(2,35)] 0 39 45 0x37e88a79bf4453c210f07f6affe54bfd8000006049e1fffffa6fd7fff4e000c09bce2242de666666667f9ffabf596ffd4803111f17890878b6484fcdc2429e66f1210f3789087999084857d492627e7dcbfbdf5fcffdfc03111f095fdafed68000000006243e10b79bd4453c2efefd7e78ffe00000189379b84853c3eff775f3abfdddc001911f9c4485bc33efff7f7abfdffef01910f9a19aef5fefbd1f9ff7d80c447c5e2421e709215f28890b79c24857ce1242be1803ffbfdd7fafff7c0c887c84242be8d9213f22490a79104c53cc3242dea21215f7fefdcfbaff6dcdb81888f8bc4843ce2242de2d9213f328890b79944485bc3783a220f0db14888fc3783a220f11783a210f0c01ffdff6bfd7ffbf06443e419315f20c90b7a8e4843c216f7daefde887f7aeff41888f8bc4843ca1242be511216f28890b79384853c9e2421e617fadbff517feb6ffd0c093d0a1088857d09b14884fc3007bffdaaff7ffb7619137906485bc300000ffca7fedaff61911f847cbc04defd5e7bfc4dedfdff83111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,37),(2,35)] 0 45 54 0x1c24857ce2242de711216f428909f9c24857ca1242be6f1210f33377ef3cdfafb7f00001888f91a14453d0a2427e6f1210f28490af9c4485bce2242de6ffdeb3fe57eff80003111f317890879c4485bc2ffebeff7afd600000181379384853ce2242de1b629111f9c4405bd21242be686cfd6dbbf5bcff80003111f337090a78423e1bff71bff87ff000000c88fce2242de6f1210f38890b79c4485bcde2421e2f1210f38890b79c24857cd0c2423e66f5dde2dc4faff40003111f38888a79b84853ce2242de6f1210f28490af9c4485bce2242de1802fbcf7d77bef8000c88fc300000bdfaf7efc80019117bf57fcdfc7fbff4000c447ce1a229e6e1214f36c909f99b84853cdb2427e1bc1d110786c8c4443e66decbfbbf5feffd0003111f38488a79c24453c210f0bfc3fe3fe1ff8000006243e1fa77d23e95f4efa000c887ccccccff3ff3febfce7b8006223e2f1210f17890879c14453cdc2429e10a7a14484fcce1242be1b8251127986d8a4447e6a39210f67ed7c7faf67def001888f9c04453cde2421e6f1210f0de0e8883ce2242de711216f38890b79c4485bc30effffaf8cffffd801913799a0e4843d492429e66ffddf8795d6bdde003111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,37),(2,35)] 0 54 64 0x317090a78b24847c9ea023ef5dffbff5fc0000003111f04eddf9dfa8000000006049e2e1214f164908f8bc4843c283541ba08d00000001890f87f6ddfedb1fc0000003024f28890b79204043c26e5dbb76add0000001811793f4047c9b2427e1b66501379384853c8e2027e00a78b6484fc5c2429e2e1214f17090a79c4485bce2242de2d9213f478908799be0558940148000000c447cd52229e709215f38490af842be2f1210f38890b78bc4843c5c2429e511216f278908793b404fccc4c97f7debdc0000006223e6a5114f16c909f8421e711216f0843c210f0843c210f0843d1c2429e66fb95fbda5da8000003111f08b5b5adac0000000006243e2e1214f27a808f9c4485bcdf7bff6febfd8000006223e2e1214f085bcd3a229e709215f27090a799abf3feffd7db800000c447ccd32229e699114f38890b79c4485bcc5e2421e68d7d3fbfe5fcf000003111f16c909f8229e10a78429e10a785ffdbfddf5fbc000003026f0853c28d18346881a30000018117879dfbfbdf1bff800003226f0853ccc6d87f77ebfdd000006223e691114f17890879c4485bcd4ca021e711216f38490af9c4485bce2242de711216f38490af9a36f77e97077bf00000c447cc3ff2d7fe5affc00000181279384853ce2242de66666ffdefbfb5f2f400003111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,37),(2,35)] 0 64 71 0x25080a7926404fc49c2429e505014f17890878b6484fdffbbf1f28000000006223e2e1214f0843c552027e24fd013f3fcffd7fa800000001888f8bc4843c216f085bcc5e2421e10b798f72feffd600000000c447c5b2427e10b784df57fabf5400000003021f282809f9384853c5c2429e2d9213f4feffd7f8a00000001888f8bc4843c215f0857c215f0053ddfbf73febc00000006223e2f1210f17890878b6484fcc932027e22f1013f17090a78b6484fc5b2427e2f1210f17090a7bcd77ef443c0000000c447c5e2421e509215f28890b78b84853c8fa021e4e1214f117090a78b84853c5b2427ef95e7bfe4d80000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,37),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,37),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed37 : checkOwnerSeed 36 37 = true :=
  Free.cover_seed r36 (by decide) top37

set_option maxHeartbeats 0 in
abbrev top38 : Free.Cover 36 (Cert.seedSt 36 38) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,38),(2,35)] 0 0 14 0x1a934853d062621e6824d214f12a909f8934853c49a429e825215f31290afa094857cc32021e41d216f0c00000b351f9ff66e8624de625215f218908f9274053c89a429e180000166a3fbfecdd0c49bc4ca423e24d214f50e90b79894857c216f34088a78000002802c1eac258c447c89a429e40d010f132908f8994847ccfa229e265211f000001ff6fe7bddfa1888fa924c4fc89a429e611010f55480b789e4053c4ca423e6000001eedf4ffb9f63111f312690a788f4843c47a421e44d214f258809f9294043c2000000676fdcfdf391812798000003713d7fafbd8c447cc215f0857c83a42de44d214f0857c215f0000003f6fee3dfba1888f8934853c85a027e10000000bb6f6fff6f8c09bc93a029e29d010f11e90878934853c3000000036fefff6cb191378000000fb5e7eefa58c447c216f085bc216f11508809f88f4843c014f085bcc0000003d9f94b6fac6223e239013f21080a78a1404fc2000000026637b1bd01810f80000003b777feff98c447c47a421e24d214f216809f88a404fc4c90a029e23d210f000000022fcff56fb1888f8021e415014f112a4a213f0843c49a429e255213f12a909f980000000b7f6fe7d08c447c49a429e235013f11e908790c4047c4502027e27d013f132908f9224043c47a421e00000000dad7f89f43111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,38),(2,35)] 0 14 24 0x330e90b79864c57cc3a42de61d216f30e90b786000fff6edfdcfedde3226f30e90b798f4843cc4a42be001ff7f2de5cbbff63111f330c001f6efdbbf5ee0006445e63d210f30e90b7998f4843c47a421e225215f0007cbff6fee7dfb31888f999987485bcc7a421e10001df3eb1f7cfbe78c087cc3a42de180000dffb37fdaff70c89bcc3a42de64d214f0003e3f72fefb5efb1888fa934853cd07a421e619315f0c0007febcbfff7d7dc604de6425215f330e90b788f4843c0007e3ecbfaf77f6c6223e68a3d210f0853c87a421e825215f51e90878429e100000001b5fef7ffc8c49bc0002efbdafbfa6fec6223e68661d216f080001ddf5bbbedf77c6049e425215f208909f987485bcc3a42de1000000001028281410c08fcc0000e7fdbf36d7eac6223e6644d214f31290af987485bc210f11e90879a44453cd22229e24d214f00002bff6beff8bb31888fa934853cc3a42de625215f22690a7a064043c87a421e44d214f30e90b78229e08a780000dff9395fcffd0c447cd0cc3a42de10878421e826464423e10878421e10878421e224c84629e10878000017c3797fa77d8c447d4aa427e86425215f250808f9134853c89a429e411213f0853d47a421e23d210f11e9087987485bcd0a229e0000037ed7dc5afe03111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,38),(2,35)] 0 24 32 0x11ba427e66661807fef3fb777de7f78c89bcc9a429e100000001367bf3df98c487c3f7f8dfdbbbff7fec6223e6666182b3f59fa4bd67c000c887cc3724e224f0db95888fc37a3e220f081fffffe4bdffffcdc604de61d216f31290af987485bcc2000007e96f4ffa7fd1890f8229e23d210f03dfcada2f4ff56fb1888f99986f47c441e1807ffff736d7ffee78c89bc84a42be080000ffba3df7c7fe8c093c210f12690a79934853c49a429e624d214f03df5bff6fadfcfa11888f9aba4c43cd0ccccc3a42de180753bd7b7e277aff8c49bc83a42de63d210f31288a7808f39beb7e7beffd8c447ccd0aa427e661d216f0853cc842229e013df7fecfdfdbff63111f57a9087aba4c43ccc4a42be661d216f32690a79934853cc7a421e61d114f005f7bff67e3fd6fb1888f99999894857cc3a42de61d216f0c00ff79fdbeeef3fbc644de61d216f21e908798f4843cc9a429e61d216f085bcc32229e002f77e4df47fbcd63111f3351e90879894857c30017fffb6fedfff6f18137987485bc300001ffe6ffd3dff91911f8421e64d214f080000003cbdf7efbb46243e61d216f080000000cbdf7efbe46243e0037f7dedddb79f463111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,38),(2,35)] 0 32 40 0x17f8bbfc517e2000000c08fc5ea421e1cefffdef15ffffc000c89bc36e56223f28a90b7867fffbcfcd7ff79fdc3226f31290af9894857c83a42de41d216f0853d47a421e24d214f11e90878934853fff7ee6f9afb8b7fc06223e2dd213f328690af98894857c83a42de41d216f21290af8934853c47a421effbf77fe5fcf7bff43111f17a9087945485bca1a42be1b72b111f907485bc200dfed7b4daf7fb5e18127a094857c200001eff4fbefdfff181378994847cfff5fefdd3e9ff77ec6223e2dd213f17290a79c5485bc5ea421e715216f0853c9ea421e515216f28690af867fff57f6cffebf0003226f0cffdff6dd9fbffd000644de6825215f20e90b7907485bc83a42de23d210f30e90b7a7652cffb3f71effd0c447c5ca429e4e5214f30db95888fcc4a42be41d216f31290af98f4843c49a429e10b78600000006d7dffedd63226f37d7fbff6beefdf8b1888f8bd4843cc21e7f6fcf6df9fdbe018127a87485bc83a42de41d216f20e90b790f4843c36e12223f31e90879134853cc3a42de63fbff7decbca5b7f63111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,38),(2,35)] 0 40 47 0x1c14453c9ca429e690d215f28a90b79434857ce2a42de6adcac427e1807ff7bfb7f5ffe800c887cccff67f8ddcbfbfd78006223e715216f37a90879b94853c37a3e220f38a90b786f47c441e1bd1f110787d9eecf765bb3dd9003021f333fbddf8bb2febfdf801888f9b94853c2f7bbf7d76f0000000189378229e6fd114f36e909f9bd4843ca2a42de1c313112f86dcac447e435316f0853d0314f41e9087f34fdde7b5f7f4de00c447c5ba427e6f5210f37a90879be4453cdca429e715216f37a908786f47c441e869ad97b7dedfddfbfc03111f37a88a7a15484fca2a42de6f5210f350e90b79094857d47a421e8a49313f12098a7ffef35fbb5f7fe5d80c447cdca429e1556eabf517aa000000c487c3bfffabfb6fff5f800191378593264c901264c99303022f448626215f21290af86dcac447e425215f20e90b7a8f4843d47a421ffebff7f64e57f3ff03111f16e909f945485bca1a42be6515216f0e287889bc36e56223f11801a315f20e90b786f47c441ea3d210f51e90878904c53c47a421fefbfe5f0de5febdf03111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,38),(2,35)] 0 47 58 0xbd4843ca2a42de10a79c5485bccccfff6fefbd9f94000006223e4e5214f38690af9c5485bd0d2021e4e5214f357a9087ffeef1bfb777e00000c447c213f084fca2a42de855213f0ffdfbeefdbf7e800006447e715216f27290a7a15484fc5ea421e855213f33fbdecada2fcfe00001888f8229e70d215f38690af9bd4843c300ff7fee6deff0000191379efefadffb7f6f80000c447cd12229e164c993260499300000c08bcdea421e715216f333ffdf3b7f6f6fd80001888f91a14453c210f34288a7a15484fce1a42be715216f337e9edbff67efec0001888f8657930af24158000003224f0a346891a1068d000006045e1dfffd5fdb7ffaf0000c89bc22c58a162458b16000181179999ffefb5ffb3f1fe0000c447cdea421e66f5210f38a90b7986dcac447e715216f38a90b78607ffacfedf7f780003226f330c53fef5ecfc9be9ff40006223e6e5214f37290a79c5485bce2a42de610a7ac34857cd55a128c4fccd492627e6ed37f7dedddb790003111f38688a79c5485bcdca429e6e5214f28690af87fffcfbbe5fff3f8003223f38a90b799a7de6fcefa7f7fe6000c447c5ba427e4e5214f28690af9bd4843c3f7efdabf6efdfb8001911786dcac447e67fdbf95fedfddfbc003111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,38),(2,35)] 0 58 70 0x216f1180ce211f085bc010f16e909f9224053c216f27c80a7d34fddf7b400000000c447c5ea421e2f5210f256809f929404fc214f127a808f93e404fcf5b4fe6fda000000006223e4a5014f084fc215f27290a799f7ef35ffb500000000c447c5ca429e22dd5c427e22e5214f17290a7fbaffdff9380000000c447c5ba427e515216f26e909f99394853c62a42de2e5214f17290a7a37484ffcf7fcbe1bc00000006223e22fd045f9bffffed300000003026f24480a79334847c9ca429e4cd211f166908ffeefdcdfb5e0000000c447c216f17a90878bd4843c5ea421e1ef6fbf6f97d0000000c09bca2a42de2dd213f27290a79394853c49ba427e4f5210f28a90b793d4053c5ea421e2f5210f17290a79c963f05933e0000000c447cd5a229e64e5214f337f5fbbff6fe0000001888f8421e10878421e4e5214f343ff97fbf76fa0000001888f842de2dd213f17290a78b34847ce1a42be2f5210f17a90879394853ce2a42de715216f38690afa37484fce675febb89eb0000006223e6a1114f17290a79c5485bc5ea421e10a793d4843ca2a42de515013f0b7ebfefddbdf8000006049e137f7f6ffb6df000000c093cf3b2967fdbfb8000006223e10b78b94853c3d78299af05300000019107a9a4043d5ba427e6676faff7fe9f9c000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,38),(2,35)] 0 70 71 0x38a90b792f4047c45ba427e2dd213f280809f8bd4843c444fffb7ffc8000000006427ef7bbf1f64000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,38),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,38),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed38 : checkOwnerSeed 36 38 = true :=
  Free.cover_seed r36 (by decide) top38

set_option maxHeartbeats 0 in
abbrev top39 : Free.Cover 36 (Cert.seedSt 36 39) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,39),(2,35)] 0 0 14 0x12890a79854043c94a029e18000007f77ffbcdef0c89bcc5242be269211f3000003feafdf79b761888f8944853c2000001860e1c3850e181178944853c8a2429e6499011f45e8087908485bc482421e000003bc9bb3f7bec3111f52c909f92d404fc014f12890a78421e6000000fddfbfb3dec3111f30857c215f0857c8a2429e210af98904843c000000e3bf1eefdd86223e1a11d01279084053c85242be008f9244053d44242de18000001d77f7fbf8f0c89bc4a2429e0000007ddf96f6e6c3111f3085bc8a2429e10b78904843c216f0000001eefdff9f941888f8944853c86a027e2420000001ddfafffd5c3013f20c80a79144853c84242dea4d016f12890a7842be10b786582c447e241210f0000000ee75be3d421888f90b404fc4013f30857c0000001bbf7bcfdd86223e259213f30c0000000abebf7ff48644de2259213f004fcc902029e259213f12c909f8000000137e33ddf80c447c4a2429e241210f11280878944853c4a2429e241210f20a80a78904843c44482421e000000011a3bc7fe83111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,39),(2,35)] 0 14 23 0xc53d0cc2000264c883264c99218117988485bc8a2429e10003ffd777ebbff5f0c08fcc2a427e180001fff67fabdfed0c89bcc2a427e10af990003bbaf66afb9f390c447cd0cc4242de6241210f0003b7feefdebbff61888fa924c4fcd10c214f12090878429e621216f0853c482421e1087840000000dd77fbbfdc3121f0453c00071abaad7f67f986223ea59213f422890a7988485bc8a2429e621216f3209087980007bf777e7f55fb0c447ccc4242de621216f080000efe33f3bd9df86043e441210f0c0000f3fbbffdc7f78644de695114f12890a780003bfd75e7f9f7b0c447d08a2429e429215f1209087a2f4043c214f31490af8400000140850a142843122f34888a780001bff76cee5efb0c447d0210f0843d05242be100000dff76ffdafff0c09bc210f12890a78421e00002fbddbbfe3fe43111f3412c909f98a4857c882421e435011f22890a78904843cc4242de241210f000007eaebd7badf61888fa06000006d5dedafec003024f22890a79094043c85242be1800003fb772d5fb6f0c89bc8a2429e451214f20a809fa0a4857c30000079eaef3f75e61812786000009fdd7fff2ffc3026f41490af842be829215f12090878904843c3000000066febff5e618937988485bc4a2429e000006fdcb32a6c003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,39),(2,35)] 0 23 31 0x470909f9986e0b4447e6621216f31090b7988485bcc200f75ffec76ebfffa181379904843cc82421e10002dbf657b6bdb7e0c487cc4d2423e241210f11688a783d5fbd337a33ddfa0c447ccccccc4242de629215f31090b78607febfedde7d7fdbc3226f0803709b809c26e13706243e100013ef977cf9e7df0c487cca2429e629114f303af77dc671fbbef61888fa1a1a4847d0c4242de421216f31490af9904843c100000006afdf7bff6181379894453c06ef5ffbbe3beffd06223e1801d665072c4000000c883cc3686a221f0803870e183830e1c386045e1007fcfff71f7ff3ff0c093c85242be621216f32890a79904843cc42229e621114f00bfb7fe67cfd3fb61888f999a904843c3007fbcfeedf779fde1913788a4857cc4242de429215f0843cca2429e003fefbddbafd3fec3111f334352090879988485bcc4242de641210f31090b7988485bcc4242de641210f0400007ffb0fef69ff86049e600758bd51f87f7fec3111f34431090b7988485bd45242be1800faffb77ee5ff6f0c89bcc4242de621216f320900001fd767fafcff50c093c200000006afbdfdef61890f800ffbce67acf5ffb0c447ccd1b26001ebfeddfbd7fdbc3226f31490af8429e629215f32890a79944853cc22229e001fef7ddfbd36fcc3111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,39),(2,35)] 0 31 40 0x42de2f9210f28c90b7946485bca2242be29105442be100ff767f26cffdd9f0c093c8a2429e180001e7f37ffbcfef0c89bd05242be251214f37fbed7fe2fdf79f761888f8b8484fc215f17c908786fbffefb957fffe0003226f28c90b785e6f0bc9c179bc2f003124f09c3870e183870e1c386045e17f767fee47fdd9ffb0c093c84242de6421216f2209087908485bc482421ebf7fe7bc1bb3f7fec3111f17c908793e4843ca3242de46f884421e421216f21090b79144853c210f3ffbfb77ecfdfd9ff61888f99999986f884441e421216f08063df1eb8f7c7be386243e421216f0853cc82421e651214f12890a78600000005c9afcd7e43221f5e3df7fee4df5b7e61888f843f3fd7e5d2f0000003024f47c908799444857cd44242de451214f12090878904843c45242be7f79effdd7bff3f683111f33333331090b78402c58b140858b162c3022f0807bfffebb77fffdf0604de641210f32890a7988485bc200003fae6dfdfb5ee189379944853c215f085bc32c16223f12090878fc3bbff72adf1ea90c447ccd1f2421e187efdbbf767dfb8000c88bcd4df108843cc82421e641210f30857c462229e1f6eeefdddbde7eec3111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,39),(2,35)] 0 40 47 0xe2242be719216f37490a793e4843ca2242be667ff1f6efddfbdf7e003111f37c9087986fffebf6ddffd780003226f28c90b7986f884441e1b82d111f86f884441e6af884421e66a41210f0843fdeff1abaad7fe7e006223e6fd114f28890af9444857ce3242de666a41210f3352c909fffdff9cf776fad5e00c447cdd2429e6511215f08c0495002024a80300604bea21216f0c07ff7fbbbf5ffef806443e1b82d111f8a94191887a8c4c43ffcffdfabaf3fefb806223e719216f0453ce3242de13d2f0927946485bd44242de429215f421090b7a20a4857d03000000a0e59941cb019107f7dbdbfb76cee5ef80c447cdd2429e4f9210f30df108883c84242de419315f52c909f9064c57c315fffbf77daeddff3ff01888f8b8484fcdd2429e711215f28c90b7946485bca3242de1b82d111f986f884441e1b82d111f8470e225b987112ddc03025f0df108883c84242dea41210f5209087988485bc482421ff8778fd1d7af77be83111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,39),(2,35)] 0 47 57 0xdd2429e109f93e4843c9d2429e859213f43ffb5777eefdec00001888f9be4843ce3242de719216f37c90879c6485bce3242de719216f38c90b79a19ab8484fffeabde99bf19800006223e719216f0453ce3242de6f9210f28c90b79c6485bcdf2421e1b82d111f86fffe79fd5ffee00003226f0dc16888fcccfdeacdef8ad6fc00006223e689114f34488a79c6485bcdf2421e17fa99bfd7753340000c49bccccff6ee5ffbbe3be00006223e685114f38c90b78704d4443e6504d4423e6f9210f3333ffbf97fe67dfd00001888f842be66f9210f309e9b808fc31fffacfeedff78000191379999efcff3ef76eff40000c447ce2242be719216f38890af86e0b4447e719216f38c90b79c6485bce3242de711215f38c90b799a27fdd62f547e3fd8000c447c2df36fbb6cdb8000001890f8537ef47fc4fde8e0003126f38c90b79c44857ccccd0ffeffc7f38b7fea0006223e719216f37490a79c6485bce3242deae9310f33443ff3ff5beefde9b4001888f8b8484fc215f37c90879ba4853c28472124f0df108883ca2242be719216f0bfbb3fb723feecf8006049e61ba2911279104c5bcd4b2427f3f5eecbd9abfe7c003111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,39),(2,35)] 0 57 69 0x215f310857cf7cffdfeba000000006223e2e1213f252809f9224053c9d2429e7df6f6ffdd800000003111f17490a793a4853cc9ea027e7ef7eefbdda00000003111f168908f8b44847c5a2423e2d1211f24c80a78023e4e9214f317c90878b44847d1f2421ff0778fd5d700000003111f085bce2242be10af9c44857c5d2429e2e1213f0de6effbd39d0000000604de17eeffef675c0000000c09bc9d2429e10a789444857c455202de505010f27490a79980c3f8ba7740000000c447c216f17c9087946485bca3242de2719216f468908fbf5f6bff57e0000000c447cd5a229e10878421e1bebffbee75f8000000c89bc4dd2429e13830e1c30708000000c08bc5c2427e66be7fe7bc9ba0000003111f27c9087946485bce2a021e7ff7f6efddfb0000003111f38c90b78470a1c3850e18000003022f0a1a1808fc9d2429e719216f38c90b79ab8484fcffe7f9ee3bf10000006223e719216f170909f87fe479ff5dd80000003126f28c90b7945404fd4da021e4e9214f48890afabe4843f76b75dfb9f78000006223e1ff9bffdf773c000000c09bc214f0853d4da021e7ff69effddfbe000003111f338890af9c44857c214f38c90b79444857cce0262be88e9b4629e7ff06effdceb7000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,39),(2,35)] 0 69 71 0x85bcca2a027e10b799424053c216f170909f8be4843ddeff1aba8000000006223e2e1213f17c908792c404fc45f2421f3d7feff5d000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,39),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,39),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed39 : checkOwnerSeed 36 39 = true :=
  Free.cover_seed r36 (by decide) top39

set_option maxHeartbeats 0 in
abbrev top40 : Free.Cover 36 (Cert.seedSt 36 40) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,40),(2,35)] 0 0 17 0x6868bd010f52290879842be08a78000077ef7def2f760c447d0cd4ba427e6a2d215f5189887a8b4857d48a421ea45210f30e80879104c53c84a42de8c1010f45e80879114843c882629e255214f52290878914843c48a421e641314f00000221673172d2c1888f89b4847c300000735e9afcd7e41910f9864c57c4aa429e619315f0857cd0a229e685114f000007bdebbfe76e41888fa0b4857d1462621ea2d215f522908799154853c84a42de425216f12a90a7842de6000006999f3eef3583111f12a90a7a8b4857c8aa429e4b9013f22a90a786000000f9d3e7cf9f03022f12a90a7800000fe975fbbef60c447cc492a029ea45210f312a90a78000007ef7defbb740c447d48a421e10000002c27697b4bc0c087c8aa429e245210f1229087989485bc000000e7bedfdfdb06223e455214f085bc8aa429e210b78027e1087842de245210f085bc000000f7aedacde906223e241314f1229087a8b4857c86a027e419010f24a809f8027e19b1d110f8000000cd71febfe60c447c4aa429e255214f21680a788c404fc85a027e6255214f0000000c6f1ff7fe81888f897484fc010f10c57c210f0857cc48a421e0000000b9f7f67dc03111f21a80a79909485bc4c48a421e00000003db1feffd03111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,40),(2,35)] 0 17 28 0xcd0c8a421e625216f0c03fed5f79abffb5706049e441314f32a90a79914843cc82629e00ffdfebcd5fef3d83111f33331690af989485bcc5a42be62d215f0843ccaa429e00fbdbfbdf2fa7fd83111f3331290b7a04cc6c049e645210f31290b7989485bcc8a421e645210f136908f9864453c00efbf57b6a3ddfb06223e6ae9310f332290879914843c3001fbffdefe9ff7fc1910f8429e645210f0857cc2a229e08a78007f77ef5dcdbf740c447cd0ccc3000bfbddedfefefc01911fa39484fcc4a42de62d215f30c98af9114843cc3262be625216f085bcc001f2e52be7bdf6b06223e68625216f31290b7989485bcc4a42de625216f20c98af8914843cc8a421e4000bdfb94f7eefed03111f45229087989485bcc4a42dea45210f0453c000fbff7a6fedffb06223e8a45210f0c0007f6f7bedf7fdb06049e441314f34e88a78000f7fe77dfebff60c447cccc20000ff75ebbfcdfec1810fa914843c215f12098a7989485bc30000000dcffeeffe41911f8914843c0003b3f7beff9fa106223e88688625216f31290b7989485bc882629eac9010f41690af8914843cd2a229e00004fcadc5fef6d83111f452a90a78421e455214f0843c872423e10878421e625216f085bc43262be00005eeb9f5ee77583111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,40),(2,35)] 0 28 37 0x1a39484fd22a42be6445210f21290b7a914843cc4aa429ffe7fdffb9f7beefd03111f0857c5fa421e61bf2311079454857c21ffe5bfdc37ff96fc18127909485bc2007fdf1de3e3ff7c418127909485bd48a421e180001ffef3f7fbbfe0c887c210f12a90a78914843c315f3f6fe7fde3b6b37e41888f999993f4843c23b09d84cc276100001890f98452a54a910254a94003022f331290b7989485bcc5a42be625216f0c0feffff7aefbfffd06447e655214f3229087840000001bc7fe3ff183121f0f7e8f39aa3fd7fec1888f99863ffed3fbdbfde40003226f331290b7989485bc37e46220f51690af9864c57ccc6a229e635114f1f77ef7c6d1ff7fe81888f99986e4bc447e625216f0c0efdfbf7aadfbf7e06445e645210f32a90a78421e10af98914843c1df7bff73afecfba06223e66901315f331290b7989485bc85a42be655214f30c98af98b4453cc5a229e0ef79fbbce7faff983111f47e908799a3f4843c36a6e221f41690af9954853cc852229e25d213f033d6ffdefbfa7fe41888fa199998b4857cc5a42be62d215f40c98af989485bcc36a3a221f331290b78914843c48a421e02fec6e38f1fef6d83111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,40),(2,35)] 0 37 45 0x30853cdfa421e666181fdbfeed7df6ffe00c88fc30000ffd9effceffc01911fa914843d04b2623ffeddd9bbdf7fcfd003111f07fdff6fb7bbc000000604de13e31092799bf4843ccc37e46220f51290b7a89485bc84a42de1bf231107a28c4c43d4ba427e9feed4fcadc5fef6c03111f48a90af9bd4453c27a5e124f348a2e215f0bffea7fd50fffa9fc06049e901315f21290b7a8c4c43d10216f4fe7fef75cfaf77ba01888f99bb4853cca2a42be1b92f111f99114843d48a421e6a25216f0857c482629ffcff5df3df7bcbdd03111f172909f842be62fd210f348a90af92bf231087867fbffdb9d77ffb7783226f45801a315f20c98afa864c57c215f12a90a7897484fcf9bfbef3aeff9fb906223e661ff3dfffeb678000000c89bd1da429e8fd210f30ffffda7f5bffbc8000644de89145c42be1b92f111fa1c51710af84804a40200012900903023f0df918883cd03262be425216f21290b78954853c216f36f576f4c4f9f77dac1888fa3f4843d22a42be151a3468c1234680000c08bcca2a42be61193264c893264c9920c08bc84a42de181ffdffed7d7ffbfe0c887c84a42de1800038fad7ef71f5e0c89bc4aa429ffefb0ffa5d7eeffd83111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,40),(2,35)] 0 45 62 0x338a90af9ff9ff7fef7dc000000c447cdda429e64ed214f0be95bbbf793b000000604de8e5213f33080067bf77afc000000604dfbebed7fbd770000003111f0853c5fa421e10a7939484fc214f30853efdbf9ff7aed8000006223e6fd210f327e908785b7edbfe9df6e000003021f30abd5af5e397ac000006045e6afd210fef778f7deebf000001888f8427e715215f0e6cc9b3668d9a000006045e85d213f34ff73effdef1f800001888f99bf4843d20262be7fefbdffbdf7f000003111f37e908799bf4843cdfa421e6fd210f33ff7eef7dcdbee00001888f8229e1fbff97fef7f7f80000c887cccffdfdbff7befe800006223e6fd210f338a90af9c54857cdfa421e6fd210f30847d3fdfebdc73ebfc00006223e6ed214f3338a90af9c54857cd3f9ff3fd79effd00006223e66669feffdffbdf7fa40003111f37690a79bb4853c214f0dc97888fcd3edbf9ff7beffdc0006223e08a79b9484fcdfa421e1b92f111f98607ff77fbdf5ffe0003221f0c00feeff7bfaffc0006443e69bedfd7fbd7776f0003111f337e908786e4bc447e715215f38a90af88af211ffeffe6ef7dffec000c89bc23264c991264c99000181179c54857d20262be180fffebe77efff6000c89bd3fddf2756be7fdf0006223e6ed214f58a90af87bdefdd7b5bdfbc0003026f34ff7deefdefbff7e001888f9bb4853cc3725e223f35189887ffbff7bef5dffbf800c447cdda429e6ed214f38a90af8607ff7f7bdf5ffef003221f5229087a954853d4aa429fdeffdf7bdf76eff003111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,40),(2,35)] 0 62 71 0x12d404fc5ca427e4ed214f7f7febfde000000001888f98429e4ed214f3bf6eeffde800000001888f85baffd7fa9800000003021f452809f8993b4853f7ddebfd7b000000006223e915215f17690a793b4853c9da429e2ed214fee7fef7dce00000001888f8bb4853c9da429e00a7fbbff77ef780000000c447d22a42be2e5213f1729fd3cffbe77c0000000c88fc912029e485014f0fefdfafe7be0000000604de915215f127690a7a3c404fd22a42be915215f0fe6d3fbf58c0000000624de915215f47690a78683162c588100000003222f3e97f89c80680000001888f8b9484fc215f17e90878b9484fc9da429e19eefff6ef5c0000000c89bc315f3d7fefbdeb80000001888f8421e10878421e10878421e4ed214f0843d22a42be10879a7f2bf7a667c0000000c447d22a42be4ed214f27690a7a3f4843c9da429ffefb5ffadf60000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,40),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,40),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed40 : checkOwnerSeed 36 40 = true :=
  Free.cover_seed r36 (by decide) top40

set_option maxHeartbeats 0 in
abbrev top41 : Free.Cover 36 (Cert.seedSt 36 41) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,41),(2,35)] 0 0 18 0x10d492421e631215f22098a7989c4847c4b2429e291114f000017fbcb7fea7d81888f9a2924843c314f0c53cc3262be4a9011f464808790a485bc8b2429e261016f22c90a79864c57c314f0c000007efa7f7f37a06447e249210f12c90a78229e08a7800007bdc71296c0c0c447cccd492627ea29216f12c90a79864c57c300000ffb6fd6fef68191379864c57c4e2423e6000005c3defdd5fb03111f52098a79164853c4b2429ea49210f51490b79898484fc000017efbdffad7206223e4bd013f11890af907404fc8b2429e22a000007b7dfff5f3f03310f31490b78964853c4b2429e000007f7dedb9b7903111f22c90a790a485bd572021e419315f0857c215f0c53c215f000001fbef76e1dd81888fa0029e459214f25480a79104c53c210f124908786603c447e241314f000000bbef7ae5e981888f842de10b7842de249210f321280a79164853c216f124908798000002575af77bac0c447c882629e4ad014f0053c882629e271014f12490878964853c482629e00000077defadb9303111f21a809f8998c4857c492421e249210f31490b78000000df7bbf7f040c447c4b2429e261213f21a809f8600000000866bc14c03020f130909f8964853c00000023bdffbff006223e18af8904c53cc010f22c90a789e404fc492421e000000065e7fdf7a03111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,41),(2,35)] 0 18 28 0xc5bcccc5242de631215f0c03ff7fee9dbeffdc0644de1800053f09794f4a7c0c487d47222de01e7bfe6dedfdffb03111f33524908798c4857cc92421e649210f30c98af9964853c017f7fcfb9dfbdf606223e6a49210f334524908798a485bc2003ffebaeffbfd7d8181379924843c016f324908798a485bcc6242be249210f002f96e26d7baffd81888f99164853cc6242be631215f35688a79ab4453c007f7fefb9f7bfd606223ea49210f322c90a79164853c214f1130000ffebeffecfdf81988798a485bcc6242be6a9114f000fdf7be77e6dbd81888f8429e10a78429e10a78429e10a78429ea49210f52490878429e08a78003efed74bd377ec0c447cd492421ea31215f08000ffbafbddefeee06047e1800066e9f3fec5d7c0c49bc210f31490b79a84453c315f0003dfbbe77fa7f901888f99a924843d1462621ea49210f52490879124843d49b108c53c85242dea49210f085bcd3a229e0003bd12def59feb03111f4314808798924843c00037fefadffbff606223ea61213f422098a792c4047c210f0843c210f0843ccb2429e10878421e100000009f7ffd3fec0c483c4c2427e0000bbf79cff8f8103111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,41),(2,35)] 0 28 37 0x174909f8ba484fcca3242be61ba31111f87ffbf9fd79f7fb80003226f2849fbffff99e7ffff7000c89bd49b108c53cc482629feddc3f779effdffb03111f3347890a7998a485bcc6242be629216f324908798f4453c492421e659214f32098a7977feffdf3beb6e6c0c447cd202421e4f1214f0cfefbcfefafe000000644de6117ffaffde5ff5e0000c09bcc86242be431215f331c88a798e4453c492421e639114f31c88a79b0feefdf5bbf7f040c447ccccccc5242de18feff7f576dfefebc0c89bc306e3bf71cd38efdc01911f90c4c0003ffefa7ffbf4e06241e235114f12c90a7857fedfc76bff7fe80c447d1d2427e66187ff79edf77ef3fa00c89bcc5242de1817bd6bde31ef5af40c88fccb2429e659214f0cd968483c3bfd7f6f99ffbfb606223e8f1214f318090879860efdf9f7cedfbf4003222f31490b798a485bc301c3870a0c3870e181811790c4857cc3383e221f32098a79964853c492421e0d5fbda5daffccfb03111f33330c0ffdf7efbe7ffb0006443e429216f332490879064c57ccb2429e659214f12490879898484fc0bdf37efacfdaee206223e66666649210f21890af860327a864d40c9ea103224f31490b7a924843cc4a229e01af9ff7ccbbdffb03111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,41),(2,35)] 0 37 45 0x37e88a79bc4853ca3242bea29216f347effdfdbeb7feffc01888f98ba484fcde2429e661ba31111f85dbf9fb571f6fe78003024f0e30c8897c86242be183db7fe5b7b6dffb00c88fd462621ea49210f0857d0492421e259311f0c0000002bbfd5ffe006447efd6dbbd79cff9f8003111f0843cdea229e16fbb6dd9e6df760000c487cd45242de831215f51890af9a904c53c4e2423ea49210f5189887fe7febf9e5bff53e80c447ccd63242be6519215f351490b7a8a485bc30193d4306a064f50819127860017fff2dfadffed03226f5249087a924843cf7bff4b87bdfbaff606223e2e9213f34809087a3a484fc2508a845022a1140001890f870094441e183ffbffd77afff7fc0c887c8b2429ea49210f31490b79898484ffd97f77ebbdffaf7206223e519215f328c90afa464857c307ff7ffb6f5ffeff81910f98c4857c85242de429216f3150000ffdb6fffafdf819887a8a485bd46242be259214f12c90a7ff7ee7fdb7b6e6de40c447cd202421e1ffffeb35d7ffd60000c09bcc85242de429216f21490b79064c57c8b2429e831215f0c53c492421fbdffb7f75eedc3fb03111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,41),(2,35)] 0 45 58 0x5e2429e701210f28c90afac04843c307e3fff1ef78800001911ff77deffd77bfc00000c447cde2429e719215f43280878603d265078cca000003220f3fefdddfbef3fc00001888f9bc4853ce02421e6701210f0f2f797bcb9e5e800006043e67fdddbdf5daffc00003111f328c90af9464857ce02421e667fdfe9bf7defec00003111f3338c90af870094441e68d9314f4feff8ffbe67fe80001888fa464857ccde2429e701210f35249087f779effdf7bff60000c447ce3242be701210f0dd18888fc37462223f0bfbf3bf6e3fefc80006049e1edffe7fcd3ffdf0000c89bc2e7fbacfb679fee000181279a924843d2fbff1f65bddfb80006223e6d9211f09d39849bc2052000a000148000018927986e8c4447e1362f0137840a4001400029000003124f48c90af9860ffeeff7debffc0003221f3eeff96ea6d7fef0001888f99c04843cccff9ff6fefbdffbe0006223e70d114f3809087870094441e66859311f3beffddfbef7f6f8001888f9bc4853c37462223f11890af90c4857c86242bea49210f5249087ff7fef7df5bd77f000c447ce0a229e11e74e3a5953ce80000c487c307ff7f7bef5ffef001910f898484fd46242be18a78964853ffbff7defbdff974006223e62e9213f333351490b786e8c4447e1439100801488041000c097c2c015240200a9203001812f860ffeff77debffdf003221f445249087842dfb5dfbd12def5dfe003111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,41),(2,35)] 0 58 71 0x857ccc9e2429e4f1214f0857c215f7affdfa96000000001888f8ba484fc5e2429e27dffbff7d000000003111f174909f93c4853c90a029e4f5011f174909fef5feefde600000000c447c210f174909f89f67feffdf500000000c447c602421e2e9213f0d01de7be2000000000644de301210f0043c5d2427e519215f274909f8ba484fc9fa027e2e9213f17890a79b6a67bde380000000c447cca2a027e4e9213f27890a78ba484ffebff6fe7bc00000006223e108798421e8e9213f0843c210f46c908ffa2feefdf7a0000000c447c90a029e4f1214f474909fff7fe7fdf7b0000000c447d202421e1bf3fe7edf4f8000000c093cff9ff7fefbdc0000006223e519215f084fc602421e4f1214f3feb79ffbef78000001888f8c04843c602421e515013f333fecfdffbeb5c000001888f9bc4853c9e2429e6677ddfbff7def8000003111f084fc213f27890a787ff6de7f7dff0000003226f0f9f1e7ce9b3e4000006045e677c6fbff7deee000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,41),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,41),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed41 : checkOwnerSeed 36 41 = true :=
  Free.cover_seed r36 (by decide) top41

set_option maxHeartbeats 0 in
abbrev top42 : Free.Cover 36 (Cert.seedSt 36 42) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,42),(2,35)] 0 0 20 0xcc86a42bea5d214f51a90afa924c4fc000000000200000006400016fefdcfe9ff603121f4431690b7a934843c882629ea25010f5269087a8c4c43d49a421e695114f000001000000000001900001e73747fabfd80c487d0882629ea4d210f56880879104c53c842427ea2d216f51898878421ea4d210f0c53d45a42dea31310f153a32310f34888a7800004000080100200c80000cddf9aca06c006243e275211f0c53c4ea423e24d210f0453c000000040400801006400003ee59dffbbb403121f51080878600001ee5d72db97c03221f3524989fa8c4c43c000000000001000006400001fefddfd3df203121f51898878974853c8078800001fdfbbdf75e806243e10af842be10af8029ea4d210f0857c215f0c43c49a421e000000040080000003200000395e8bfde9b01890fa28b485bd472027e28a95013f524989f9800000004000000000c8000005dd3af76f6c06243ea3d013f126908798974853c0000001802000004064000001e3d8ffbfd403121f21880a78974853c93a029e10af8974853c4ca427e000000efddff3f6203111f5108087a934843cf9488000000df9bfb7fec06243e265213f322098a799224053d49a421ea49313f000000108000000001900000003a75fef6c80c487c3000000050a3468d001811788e404fd492627e485011f412e90a7a924c4fc4ba429e0000000f5ddfbf4403111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,42),(2,35)] 0 20 30 0x3348098afa934843d20262bea4d210f40843c215f4518988780fbdffbb75f67dd00c447cccd49a421e180ff7fbbf7cffef800c887d49a421e635215f5269087a934843cc5a42de62d216f085bc000100000400801006402bb7a66dcbbbed603121f3526908798b485bc300fefff7eeaffdff01910fa8c4c43c20001e7f7efcfdfdf0189079974853c002000000000000006401ef7fe75ddebff603121f331a90afa934843cc5a42de1803fff73e77bfee780c89bc30001f7f3ebf1ddfc01911f98b485bd462621e61d114f007fbfd7caf7de7b01888fa934843cc5a42de45d214f310909fa924c4fc49a421e0000400000022004032003f9ff7eedacdf901890f986003df7efdf7bfb0003221f352690879ab44c4fc215f35688a7800080000004000000c8007aefdfbbd65eec06243e10a799986001ffcefdef5ff6003223f5269087a8d4857c3000efff7eebefdff01910fa934843c214f324989f9800000100000000800c8003cb94bb9fb7dac06243e8a4d210f5269087a8c4c43d1a2021ea5d214f5189887a934843d462621e600000400000000000320007bdf766bb53fb01890f9a1a934843d462621ea31310f21690b7a8c4c43d462621e000200000800000003200021ff4eafd9ffb01890fa19a8c4c43c200018ff747cf1ffe018937842be62d216f51898879a74453c0000000100000040064000367ef5dff3f4203121f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,42),(2,35)] 0 30 38 0xcccc3fffde7f7affbcf000191379a44c3ffffb9e3bfff73c0644de435215f5269087a0600037fef1ff79ffa03223f31a90afa924c4ff77fcdfdeb9e76fec06223e66617fbfcffbe77f9c0000c09bcd45a42dea2d216f0c7fbfffdf37effff406447ea35215f38098af98974853d1f77ef7c731ff7fe806223e668f5214f351690b7a2934843cc7a229ee3ff7fefcdfdbff603111f47a90a7999998d4857cc6a42bea35215f08fd6f7f8daff5bdfc06049e62d216f30db908887ccc72229e639114f31c88a79efec6e3a55fef6d80c447ccccc36e76221f0db9d8887cc20b162c50a162c58001811798b485bc3744e020f0d8098083d6968c066ba4dc9749f9ac06241ea4d210f0c0007bfdf97ef6ff406447e6397735efd9b7bff603111f347a90a7841ffd5bef897ff00003024f31a90af98b485bc20ff1f7f62effc7df01812790b485bccba429e888813ff7baedd7bbdd603111f476909f99a364c53cc307fefff7ee3ffdff01910f8601fdffefde5ffbfe03221f40853d462621e10af8964c47cc5a229e097f77efdccdbf7403111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,42),(2,35)] 0 38 48 0x19a0d4857c37666223f30dd99888fcff7fefb5f9aff7f8006223e66141370927999a8d4857d45a42de42d216f0c3ffff99f3bfff7000644de42d216f5189887fefb0fba757eeff800c447ccd20a421e666167f6fcdad79fdbf000c093c10f7fffb3eeffffe001813798b425189fa934843d1462621e249313ffdbbb3b7aeff9fa001888f999990d4857c85a42dea5d214f51a90afa2924c4fff7dedf5fb9fd3fe006223e6666705210f0ae9754b9a1dd2c00006243e61bb33111f9a8b485bc86a42bea2d216f08006600130019800806047ea31310f5269087867484443e7bf479cdd1febff403111f3330fffeafecfbfd7e0000644dea2d216f51690b7a8b485bd45a42de824d210f45189887feebdfb9677fefed00c447d20a421e66905210f0fe7beffd78f7fe0000644de435215f51a90afa934843cc4b2623e265213ffcf5bff5eefe9ff901888f9a3b484fccd11462621e825d214ffcffbff6eef7ddfa01888fa3b484fc37666223f318290879998b485bcc6a42bea2d216f21690b7a8b485bc30ffffee74efffdcf019137ac04c57d49a421e835215f0c43c49a421ffbb53f2ad17fbdb603111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,42),(2,35)] 0 48 71 0x1a2c4047c45ea429efbf77fef4000000003111f3380d6111f30847c92a027e6505013fddfe3df7ec00000001888fa3b484fd1ea429e2f5214f24480a78a3b484ff33feefdf9800000006223e64f5214f3f5ffbff7ee00000001888f8421e108785e7ff3fe9df00000003021f3f9fdbff7ee80000001888fa3b484fccff3feffdfbb00000006223e8ed213f476909f8c14843cc60a421eb01315ffcdebff7eea0000001888fa3d4853d1da427e68f5214f27a90a7fabfdffbf378000000c447cc5a202de8ed213f30853ff6feffdfb1e0000006223e664f5214f08006600130010000006047ffbbf7defddf8000003111f47a90a799fef7dffbf77f000000c447ce0a421e6705210f346e908ffefbdffbb75f800000c447cdea429e6905210f0dd99888fc2b972e5c3872e00000181179862defbf35fefdddf000003111f37a90a786eccc447e15ff8fbfb177fe00000c093cff7f6ffddbbff000006223e8ed213f0dd99888fd0ea423e87fbfd7fefdddf800003111f30dd99888fc205fb76b76ed7e000018127a27eff9ffbf77fe00000c447c60a421e6f5214f09f9d808fc3ffbf9fd76f7fb8000191379a23b33109fa7ebfdfbbb73fec0000c447cd0a229e17fafcff1f1febc0000c093c2becfd7d1eefb3c0001812799feffcffaf77fee0000c447cccd4ba429ffbff5fefddffbc0003111f482908787049c441e6ae9310f4fdffb7f7eedfdf0001888f999a299484fd3f7feefdfbbde7e0006223e661fffd3edbf7faf80000c89bccc3fdeffc77ef7bff8001911fa2bb33109fa8d4857c30ffefdf7eebffdc001910f87049c441e9fbbe5aaddcffbf8003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,42),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,42),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed42 : checkOwnerSeed 36 42 = true :=
  Free.cover_seed r36 (by decide) top42

set_option maxHeartbeats 0 in
abbrev top43 : Free.Cover 36 (Cert.seedSt 36 43) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,43),(2,35)] 0 0 17 0x629ea51210f5128087a944843c314f0853c4c2629e189f89e4847c4c2629e08a7800000800400000000c800003bbb93d6c7c806243e8a31310f518988790d4053c4300000f6fefebbede019137a8c485bd462621e69930000000f49941eb20191078924c4fc000004010004024006400000dcd5afd54c803121f52c988fa042be10af8984853c215f0857d4a2421e10af842be18a78984853d1492627e00000008008000000320000054b25b73c3601890f89a484fd492627e1800001f5e7dfbf5e00c88bc882629ea45013f51e809fa924c4fd462621ea31310f000000214100010001900000185127ddf5b00c487c310f524989f842de435014f085bc310f24c809f842de2278ec621e0000004040030000032000001c54d9e3f9601890fa8c485bd44a021ea99013f2228087a9e191887a8c4c43c0000000000001010064000001d7dbff57c403121f134909f90d4053d442021e2425013f25080a784000000431b18d8c403021f21890b789e4047c4c2429e0000005fd8ef43ec03111f12c988fa924c4fc882629e431013f134909f9104c53d53a021e269213f524989f8964c47c00000000008000000640000005e5b377b8403121f1289087a8f404fc88a023e4a5013f25080a7aa5404fd492627e100000007f5ddfeba00c093c00000000800002000640000001e9afb3e6803121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,43),(2,35)] 0 17 25 0x610a78429ea39215f0853c214f0853c86242de439215f52890878229e10a7800040004100200400c8006df7153670fe5806243e879211f340c0033283d26507ac006441ea31216f23090a7a944843c30000af2605e0c2bc0191278621e0001400c05208010032000d1f29e84abfd601890fab64c53cd4d2427e8631216f53090a7a8c4c43d4a2421e261214f35288a7800050024120210400c8001c552c96dcf2d806243e66a61214f534909fa944843d4a2421ea31216f5189887a944843d462621ea41314f0857cc7242be18b7800040000100000400c800059b9ab5faad9006243e810878421e10878421e425213f4518988789e4847cd3a229e000100000400801003200016eeee4f593f201890fa9a484fd0d4d2427e261214f41c90af935404fc8c2429e1800077f3e6ff75df00c093d4da02dea31310f21c90af860000009dd4ef876c03221f000000200408800001900001ba4e0cb97fb00c487d0300003ee5e72fb16001910fa8c485bd462621ead1313f5189887ab44c4fd4a2421e431310f518988786788c443e189fa8c4c43c000010040c4190200640000d55558c306c803121f313c908f89e4847c016f22098a790c485bc84a027ea31310f52098a79904c53c00000018a100000006400006e93832e77ec03121f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,43),(2,35)] 0 25 32 0x1a3e4853ca12421e6186fdbbf7e75fb80000c88bd15e1a884fcc6242de839215f0c38bedab7b17db5680644de431216f21890b7a944843d1492627e13dcdfd9d8f76fec03111f3470908f99a384847d0a2421e631216f5289087a404c57d4a2421e631216f44401ee6fecec7bb7f601888f99a944843cc6242dea51210f31890b7860759941e93283d6403220f0c077fffbfbe5fffe806447e818000a3a51508c94700c887cc82629e8a31310f31890b781ffaff3a4cddf6300c447cc314f574988798e4857c214f518988798c485bcc4a229e08a7800000001000000100c807bdf7bf3774ffc006243e666631216f0c03f3ffbe3fbfcff806049e631216f53090a79984853cc92627e000180010440841003200f31f6f2d8bbdc601890f99998c485bd1e2427e1803f77f7e6fbfddf00c093cc6242de631216f0c00077d3ba9de4ef806443e625213f31890b7a8c4c43cc6242de6b5114f0001000000000000019002e3f57f63bd0fb00c487cccccccc6242de479316f51898878600006bcfdcd7dff803120f324989fa8c4c43c00000000000010100640038d7d7dbf757c403121f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,43),(2,35)] 0 32 38 0x33348490879a8e4857d47242bea39215f51c90afa8c485bd46242de18f7dfdf7d6fbfbff00c09bd4a2421e431216f4408000d5daaaf567ab806243ea49313f40cf118887d6fedf7143678fe5806223e8f1213f33333331890b7863ff79fdf9bef3fbc03226f5189887860001ffce9fffdd7c03120f4124989fa8c4c43d3ef71afaf37feaf8806223e1bdfde7f7f3c0000000c89bcd212421e613aff3f57e3ebf80000c093cccc6242de1bfeffff7b3fbfffd00c88fc243870e0c2070e1c201811798c485bc86242de8a61214f5189887a8c4c43c4a2421e641314f5189887bcf98fb792cddee300c447c210f3333330c5f72fb9784bee5f006443ea51210f21890b7a040007f8dfc7fe3ff003121f40c000000beaffdfdd806241ea31310f307e7fefe9af3f7201888f99998e4857d46242dea39215f51890b7a06007effdd9bf5ffb803226f5189887a18d4453d1462621e37febfce93b77d8c03111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,43),(2,35)] 0 38 42 0x3478909f984244891024489000003122f08489122048912200006245ea31216f51890b7a8c485bc21efff7eb6dffeffe01813790e4857d47242be10a7860003fbc35f7d6fec03024f568989f89e4847d49260000005703ab81c403223f13090a7d5ffb775727ad9f900c447c5e2427e661fdbdc7d6f740000000c89bd1e2427e6661bc35111f987ff5fefdbdebffe0003226f51890b7a8c485bd47242bea31216f21c90afa944843d4a2421e88a41314f0857d47242be89163acdc95afd56c803111f48490879987a3468d181468c00003222f45c9bef9dfa575f3bc0000c49bccc3786a223f31c90afa8c485bc22a54a942a54a952a018117a8c485bc3ffdfffeeaff7fffa01911fa8e4857d47242be901315f5289087a944843c87242be18a78984853d1492627ff1fe2a944b6e796c03111f478909f986f0d4447e666a31216f51890b7a8c485bd46242de1ffeffff797fbfffd00c88fc31f2fbfad6c5f7f5a019137861ff79fdeddef3fbc03226f5289087a10e4857d4a2421ea31310f0c53d1462621ff5fe368c589779ec03111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,43),(2,35)] 0 42 47 0x8f1213f330beff3ddbfbe0000000624de6f1213f3330ff7edddbf3efdc00006445e61ffd7fbb6f7afff8000c89bcc6242dea31216f21c90afa8c485bc87242bea51210f5289087a28c4c43d482629e10af889e2118a7c58eb33356bf55b000c447cd1e2427e614035092784448912044891200003122f51890b7a8c485bd46242de18ffde7d7f6fbcfec00c89bc87242be8f1213f0853d462621ea69213f45189887d5ffb757727ad9f800c447d1e2427e61bc35111f84fccc249e6249413f1c90afa0be3110a7a0e4857d46242de439215f0cffffef1dafffdf300644de18fdf67e3e4ff7d9e00c093c203dfdfceefbfbffc01813790c485bd1087242be180000027753be9da00c887fefdcdd27065cffd006223e6f5114f30de1a888fc3786a223f351c90afa8e4857c2fed3ffc26ffb4ffe018127a8e4857d46242dea39215f0cffffef9dafffdf380644de18f7ffa63d6fff4cf00c89bd20262be431216f5289087a8c4c43d55b108c53c492627ff7ee6e83832e7fec03111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,43),(2,35)] 0 47 59 0xe12421e16cfbffe3d1e0000000c09bce12421e709210f16680b799fcf3bef7f6ef800000c447ccc20240890224488000018117a2344c4ffefedffbfb76e000006223e695114f337c90a79c24843c3fdf977efcfbf40000191179c24843c3786a223f3b9ed6fefedff800001888f877ffdf7ced000000003226f337c90a79c24843c252a44a852a54a00001811786f0d4447e1081414020205000000c48fcee7b9bfbfb7fe800006223e61bc35111f86f0d4447e8861314ffbff7fefeddbb00001888f8421e6618fffdee7d6fffc0000c89bd20262bead9314ff3ff3fefedbfb80001888f8b3445bd212421e1284502221150880000c487c3786a223f0ff7ef5fbe3efdf00006445e6a61214f4fbf75fef2dfbbc0001888f9c24843c210f178909f99a54c7fef373eb7de68000644de295316f534909ff1ffb7f7f6ffd70000c447cde2427e6688a69213ffbff77efedffab0001888f9a424843cd47242be439215f51c90afa8e4857c3786a223f534909fa944843d3efede717b7f8fe0006223e6f1213f0de1a888fcc3fdfbf5ef8fbf7ec00191178437fb5adf4bdfed0003024f0c3ff7f7bfb9ffef0006443ea51210f444fbff5defac6fbdc001888f9be4853ccc3fdfe7eebebfdf00001913785cd7c7dd79af9f00003126f33418452210f51c90afa8c485bc23e7cf8e3e7cf9f20018117a8c485bc3786a223f51c90af90e4857ce0262bea51210f5289087a20984853d462621ff1fe28964b6e794003111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,43),(2,35)] 0 59 71 0x478909f98029e309210f6bff6fefe000000001888fa384847c5e2427e2e1211f170908fddff9ff5f400000000c447d212421e6953cefff4cfac0000000191378414a952854800000003022f478909f926404fc016f28c80a7a424843d1e2427f17f8ddddd800000003111f178909f9294047c912029e8f1213f4849087861ffffb9f5800000003226febff3febe800000001888f8421e600a78421e1087f1ffb7f7f680000000c447c5e2427e8f1213f278909f93e4853ceedfddfbfb600000006223e909210f43e8087914649009f88b6405bd1e2427e7f3fe7bd75b80000003111f0febef3fbfbe0000000644de8f1213f47c80a7993e4853febf5ffbfb580000006223e6909210f30853fededffbfb7c0000006223e8f1213f33fbbf7fefedf8000001888f9c24843c210f084fcd11c1e8807643b219100000006243fc7beffdfdbf8000003111f0fefaf3fbfbe0000000644de909210f484908786f0d4447e161c387061438000000c08bcd4c2429ff7ceffde5bf4000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,43),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,43),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed43 : checkOwnerSeed 36 43 = true :=
  Free.cover_seed r36 (by decide) top43

set_option maxHeartbeats 0 in
abbrev top44 : Free.Cover 36 (Cert.seedSt 36 44) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,44),(2,35)] 0 0 22 0x18421e6108798421e0005ffbbd7f67fd803111f568989fa954843d462621e66255210f524989f800060080080000000c80000fb2fabfd7db006243e6626d213f5189887a8c4c43c852027ea35216f5189887ab44c4fc4ca429ea31310f0000020064018030019000064efc56703e000c487d04fa423ea51013f568989fab44c4fc313f00005fdbabff77ec01888fa9b484fc47a42be180001feed5fefddc00c89bc972029e180001fade7f5bdfe00c093c210f52a9087a0621e19b15111f800000000040000000c80000ef7eadbcea3006243e265214f264809fa8c4c43c210f0c53d462621e000000000000204003200001fdeebff2ccc01890f9a954843d492627e10afa8c4c43d54a027ea9d013f30000004000000000019000005c4f5febf7600c487d492627ea31310f0053c94a029e1887a90480000035fb9fbf53006049ea49313f0000000000004800019000003ebe5ff9ba400c487c4aa421e10b7842de0000040008010020032000001cfebfd7bac01890f90f4857c310f123290a790a484fc310f0c43c4ca429e265214f0000000000040000019000000ef75c5bfe000c487c4aa421e435014f0053c4952027ea35216f00000000042080000190000006ef4a5b7f600c487cc6a42dea55210f520809f90f404fc93a027e26d213f136909f842dea35216f0000001be9ff79a401888fa8a4053cea40000003fd77effd003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,44),(2,35)] 0 22 33 0x6661068d1a2460d1a00000c08bc31ffff7cee9ffef9c01913790f4857d0210f40453c316f413290a78beb7feff4bf9f4200c447cccd1ca423ea55210f31a90b799924847c114f31e90af83f97feff55fbf6600c447ccccc6a42de655210f52a9087860f7fffbf9edfffe803223f52a9087a2954843cc82629e08a783fe5f0fe5bebdf600c447c30358941ea3282000019107a8f4857d4aa421ea55210f3518988781ff7febf1dfbff600c447d1a2627e6663d215f31a90b798d485bccca429ea55210f12a9087800000030000000000c8077bff67a37d6fb006243e66a55210f52a90878429e629213f52a9087a954843cd72229e000000020000000003200eefbdeebea6fec01890f98d485bcc6a42de641314f001100000400801001900377feff4f3bff400c487ccc214f52a90878429ea55210f31a90b78000a4000200520800c800cada3f8fe56fb006243e6635216f536909f9194853d4aa421ea55210f52a90879904c53c0000000000800000064003dfcbf97aaffd803121f23290a7a994853c8ca429ea55210f56c8087a954843c30000005f6fdefeec018907862de0000002000000000032000effcdcafe7fe801890fa9b484fcd1a2021e435216f12a90879924c4fc0002000000400000064000cffbfd71effd003121f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,44),(2,35)] 0 33 42 0x66666a35216f21e90afa8c4c43c210f45189887a28c4c43fde6bff6baffcbb3006223e2e5211f330a9ed0f627b53d800006243e1c32b11079a8d485bd46a42de1fff5ff6cf7ebfede00c89bd46a42de818003feeef777bfba00c88fcdd7faee27aff5ffb006223e8fd214f3347a909f986f4dc447e17aff7fef75fef00000c09bd46a42de63d215f31e90af90d485bcd14ca429e8a41314f12a9087a924c4fe1d7bff792bfc4fa006223e64fd214f333351a90b7870cac441e19fd7ffebb5f5fffa00c88fd46a42de8a41314f467f8fdcf6bfd7bec01888f84e14404de61bd37111f85fff2bfbe57ffc00003024f331e90af98f4857c87a42bea55210f21a90b7a28c4c43d1462621e649114f13290a7fbf737ef55c5bfe000c447d21a421e6a3d215f31a90b798d485bcc6a42de435216f40c0166507a0ca0f59006441ea55210f432288a7a7bff7deee4a5b7f600c447d1ea427e8fd214f33331e90af870cac441e10a7a954843ccca429e863d114f524989fa18f4453dd79bff7b8fe1fe1006223e666635216f31e90afa8c4c43d5a2627e66bfdfbbfd3feefd803111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,44),(2,35)] 0 42 56 0x1a98405bc2fef6f79fadfde00001810f86f4dc447e1bd37111fa7bff7f8fe5ffb00000c447ccc22bfd5d5fabaff000018127ab44c4fd3dff9ff7faff5c00006223e70d210f0bfd6eff7b9df0000006241e667efbd7fbfd7fef00003111f37e90a79846fdf9dbbd3bf780003024f0853d492627feffdbfbfd7f6f80003111f3334f7feefdfebff7e0001888f9986f4dc447e1bd37111f9a432b108785fefeef9fdffbfa0003024f21e90af9a7bfd7b47f5ffaf8000c447cce1a421e643d215f51e90afa7bef7deff5ffafc000c447cce1a229e1433b0927a8d485bd47a42bea3d215f51e90af90d485bd46a42dea55210fd7fefdcdcafe7fc001888f99bf4853cccccc37a6e223f0bbe7df36f9f7cc00006243e643d215f21a90b7a29b484feca59fb7fae3dff8006223e66686d213f351a90b798429e6249313fa7beff5debfb7fe001888f9c34843cdfa429e8af4dc427e68af4dc427e1fffbcf4ff7f79fd000c89bc37ffff78eefffef9801913785ffff6f37dffedfe003026f351e90afa2924c4fd3ddf8fa2fabfdfda006223e6fd214f33330fffaffb2fbf5ff6f00644dea35216f0cf7fdbf3faffb7ff00604dea55210f524989ffbfc6fe5d5ffbff600c447cccc214f351e90af88f4857c31ffeffd5abfdffb801913790f4857c86a42de18003ff6bf7b7bfda00c88fc210f52a9087a0621e2a6064621f4dfdf7af56de7d1803111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,44),(2,35)] 0 56 71 0xbd484fc5ca423e491014f27a909fac34843c5d202de8f5213f777ebecbe000000001888f8468d1a3068000000003022f084fc45ca423f6f7dffbfc000000003111f17a909f8a3d484fd1fa429faffdffb7d000000003111f30843cc32e6bf35f8a00000001910ff37f7feff500000000c447ccdba18447c5ca423e6499013f5869087aa0dddfefedf7c0000000c84fcdcffaff6fae00000006223eb0d210f08913264499300000006045e491014f3f5deffdfebc0000001888f8429e668f5213f14727e211fe6feffcfebe0000001888f84e14404de1bd37111f93f4853cfddf9ff7fafc0000006223e109f998427fef7dffbfd7d0000003111f333f7deffdfebfc000001888f998a393f108ffbf77feff5ff000000c447ccc20502140840a10000018117fbfb7feff5ff800000c447cd21a421e19ffdfbe775ffc00000c89bd3dfebff7faffc000006223e6f5213f308912244091224000006045e8b0cac421e76ff9ffbfd7fe800003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,44),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,44),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed44 : checkOwnerSeed 36 44 = true :=
  Free.cover_seed r36 (by decide) top44

set_option maxHeartbeats 0 in
abbrev top45 : Free.Cover 36 (Cert.seedSt 36 45) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,45),(2,35)] 0 0 23 0x621e6108798421e6a5114f00000200000000000190002eedff3ff3fcc00c487d4b2421e1311f011f8a04847d5a2627e00040600980201400320001f8bfa1fea75801890f99a06809c443e44d014f46c8087a354043d1a2021e42d013f0c0007def7af7377a006447ea59210f0857c4d2429e639216f00000000080980300190000cbdeb30a26c000c487cc62621e469214f51898878a04847c310f000004000010000001900007ddff1f767ec00c487d089a029e180003dcbe65f72f800c887d5a2627e469214f14a88a7800000000400801000c800017efd997bdf4006243e8469214f22090afa8c4c43c4d2429e000000000040400003200001fbfe7de9bd801890fa294404fccc215f0000001000004000019000007d7d3ff5eec00c487c014f1412c9087a8c4c43d47242de1a027110fa964843c00001000000008000640000177fcf79d91003121f12c9087a924c4fc4216f550809f9800000008000100000c800001eeb97bb7d6006243e449313f522809f91a4853d0952029e269214f51898878621e0000000401000000032000003bd667cfe1801890f8621e6600878621e0000037bcffcff3003111f51898878924c4fc4e2427e43d013f124989f800000000400801000c80000023b97faff2006243e269214f33544809f8964843c4b2421e0000007bcffdf5a003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,45),(2,35)] 0 23 33 0x666641215f32090afa964843d20262be1806bf35f92ecd7e400c887cc7242de64d211f0c43c1ff7fcff927b7f6006223e104c993064419000000c08bcccc7242dea59210f31c90b798e485bd4b2421e641215f31c90b7a964843cc92627e1ff1fd6dc9d5ffb003111f3080142840a1428000006045e841215f52090af8829e41215f0c1fbf7eedb9f7efc006445ea59210f52c9087a964843cc7242de62d114f07eded3be76ef7d801888f99986e904443e639216f31c90b7a964843d4b2421e659210f431488a781b8ffd5f3dd5fec00c447cccc8d2429e639216f0c07fbfaff8f77f5e00644de62d213f0c003ede9f9b73fb6006049e62d213f00400000000000000190096ffdeb3ee7fec00c487c300f7f7bfedefef0001910f98e485bd4b2421e639216f0002000008010020019007efbdfd3b77fe800c487cd0214f52c9087a964843d4b2421e10a78621e0000280800202000032007deb3bc7e2ef5801890f9a964843d4b2421e1087800100000400801000c800f6feff87e9ff6006243e6a59210f140908f800100002400801000c80067eefe9ff3bf6006243ea71213f3351e8087a964843c3000ffeafef56ffa801911f9104857cd52229e001baf7ecef9ffb003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,45),(2,35)] 0 33 42 0x11f2427e6177fe6eddc5dfe00000c093cc2ffff3f3beffe7800018137a904857d48242be1c42d110799a0964843fbfe4beae9ffaff6006223e661087a3e484fcccc37c72223f51c90b7a8e485bc3885a220f52c9087a2964843d47242dea49313f13490a786bcfddcf3db77e800c447cccccc8242be13fafcfd571febf3c00c093d4b2421e439216f0c003ff29bb94bfca006447e8757fbff75cbddbfb003111f48090a799859f3e7c78d3e7cf9003022f0dffffdcf99fffb9e00644dea59210f38098afa2964843d49a229e18b7a0621fdfdbff7accf9fc3003111f48890879999987efdfbf7a5dfbf7e003222f3351c90b79924453c4fa621ecefaff7b4ffcff3003111f474908f9998710b4441e6a592eb7fb8bfc6ff700001893787efdfb77e9dfbf70003222f0fffbcfe7f3f79fde00644de639216f32090af98e485bd4b2421e8a59210f4aef4bb8ec5febfd801888fa404853ccd47242dea39216f51c90b79104857d11bff6febb87fbff6006223e911210f3330dd208887ccc88242be61077ebbcfd57dfaec00c093d0cd2429e669214f33490a798e4453c4e2427e47bbaf7bc5f9b79003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,45),(2,35)] 0 42 54 0x6617ff79fdef7ffdc0000c093c37ff7bfbfe5ffe80001910fa964843fbff6fef79ffbe00006223e711210f34288a7987ffefaf7fdbffd80003221f352c9087a37feebdff3bf7e0000c447ccd48242be1c42d110786f8e4447eae9310f4effdebbfc7feee0001888f99a2be39109f86bee5672f997dc00003221f0dffdfdeff97ffbc0006443e88a71213fedfdb7bfe7fe3f0001888f9be484fcccc2bfddd3bbaaff7700018127a3a4c7acca0f59941ea0006441e8281211fef79fbbfa7feef8001888f998229e1433b092799a904857c88242be183fffa9f77bff72000c89bd4e2427ea59210f4ffdd5bf677cffc001888f99985ed9f6d7b4fd8000003121f0bdb76daf69fb6000006243e6a41215f0e2168883cc4d2429ea49313fcf6ddcbfe7feff8001888f9999847fd3fe1fd4ff800003121f52090afa8e485bd48242be1ffbfff9fd7effff000c88fd48242be439216f083060c083060c180006045e8281211f568989fa2757cfc1fd0ff73a800c447cccd48242be1beafff47f3abffd400c88fd48242be818003f34f92fc57e400c887d48242be1887f7fafdcff1f76fec00c447ccccc21e78f3878e3cc00001890fa2c42d10879a8e485bc37f7fffafe7dfffe801911f861fde7f5fddbcfef003226f52c9087a964843d104d2429fcbb9bf5eccbdffa003111f33087f63fe1fb8f0000006243e66441215f422090afa8c4c43d04d2429fdf3bbf6fcfbd3fb003111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,45),(2,35)] 0 54 71 0x4183060418000000003122f28090a79404853c93a027e501214f6fcdf7bfe000000001888f99867bfdfd7fc000000003226faffdffbfe000000001888f98421e1087a3a4847f3ff3feff9000000006223e8f9213f33efddffbfe600000001888fa3e484fc92a029e501214f18890879f3fedfdfd380000000c447d1f2427e89d013f3ebfdffbfe780000001888f998429fdbfbff7fcf80000003111f48090a7990bb6d00a7a444843ca02429fddfbff7bcec0000003111f084fccd0e2427e6defbff7bcfe0000003111f474908f99c44843d11d208847c28482023f236809f9d7deddcff3fc000000c447d222421e911210f4889087a444843cfaf73feff9ff0000006223e701214f33efedffbfe7fe000001888fa444843d102423e61077abbcfd77d800000c093cfbfd7feff9bf8000006223e666a59210f32c90879f7fcffdff36f400000c447cdd2423e6164c893064499000000c08bc2f7bdfeb7efdec0000181279a964843ebfe7fedf9ffb000006223e61142850814285000000c08bcd4e2427fdff9ff7fcffdc00003111f0b3efdfaf7a800000006245e1677ebccfd79de00000c093cd0b2421e69dffaff7fcff5600003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,45),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,45),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed45 : checkOwnerSeed 36 45 = true :=
  Free.cover_seed r36 (by decide) top45

set_option maxHeartbeats 0 in
abbrev top46 : Free.Cover 36 (Cert.seedSt 36 46) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,46),(2,35)] 0 0 24 0x351e90b791b4853c88a42be8108798005fbbfd3fe6fd800c447d1462621e8ac1311f35288a7800000000020000000c8000ffdff9ef5fe8006243e6ad9314f353690a7a974843d47a42dea5d210f23690a791b4853c33a32223f451898879974843c462621e00000800000004000320000b277c3f5b4b001890f9a8c4c43c50a423ea31310f2189887a09b4853cd3a229e69d114f13690a7800000000008000000c80006fdefb8b77c0006243ea3d216f52e90878029e45d210f52098a7800001002004000000c80003e1fcbfd7bec006243e26d214f0053c8a2023e4a9013f21898878600000052854a852003022f0c4fc00000022000000000640000fe6e57f3ef4003121f22098a79104c53d0000000100004020006400007ef7dff9766003121f524989f9114857c4ba421e6189f8629e8000000000000014003200001f7beeedf41001890f89b4853c014f25680a78974843d492627e000000000008000003200000f7befe9beb001890fa924c4fd462621ea49313f228908fa0629e80000065fd7fbfa6003111f524989faa9404fc4da429e00000000001000000320000033feff5efb001890f898621ea49313f0000000000000080019000000bff77efd8800c487d462621e25d210f154e809f89b4853c0000000000800000064000000dbdfbaff4003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,46),(2,35)] 0 24 36 0xccccc8a42bea3d216f31e90b7a8f485bc45e1d8dff79fdfe9ef3fbc00644de65d210f33690a7a974843c114f31e88a7abddf937d3fef35800c447cd1da423e663d216f52290af9114857cc7a42de8651211f324989f8fbdffb3f1feb7d800c447cccc7a42de10a798974843c7beffddfb7b7fec006223e10193260c9130000000c08bd0ba421e663d216f31e90b7a06000ffef7dd7affa003223f33690a7a974843d0310f0f7b7f7f6edd1f9001888f999974843c88a42be810879904c53c116f518988798621e0eb7feffdaf9f42003111f3348098af9a974843d1fa427e901315f48098af98f485bcc7a42de6631310f31e90b7a01e56d1fe7dab7d800c447cccd4ba421ea5d210f52e9087a000400000000000000c8078dfdbbbf77fec006243e610a78429ea5d210f218909f8429e6000000100400800003200fbef77e52dbfb001890fab44c4fc8da429e43d216f332098a7800000100000000000c801effd7f3bd7fec006243e6a75213f447686211f52e908790f485bcc7a42de6b1114f35888a7800000000080000000c80067fdffb8e7fe8006243e85d210f42e9087998f485bd4ba421ea5d210f23690a7a8f485bcc00000040000000000640035dc4f5febff6003121f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,46),(2,35)] 0 36 45 0x1999a8f485bc2fffff45fefffe9c001813787fdfffcbfdf7fff8003223f0ffbfffd7dbeffff4006447ea3d216f412e90878b24c0002dd7fbffdbbc00644dea41314fdff2f85f2ff5efb001888f98534bba4dd0800000003121f0bfaeefd1d9fea000006049e63d216f52290afa914857c3feffff6fafbfffd001911f90f485bd4ba421ea5d210f0c000000a50a952a4006045ea49313f5ffbff272bf9ffa001888f99999a8f485bd4ba421e8a5d210f52e9087a26f35ffb9f7fe5d9800c447d22a421e6661bf3b111f9a974843d47a42de997b7def7ddfbff6003111f347e909f99a914857cc8a42be8a45215f445189887cfddf7bcf7f4dfd800c447d1fa427e905214f0df9d888fcc3fffedf3aefffa0000191378714bc441e1fffff71e77ffee7800c89bc2ee7efd4ecfb9fbf00181279114857d0314f4ddf8fb2eebfdfdb001888fa3b4847ccccd47a42de1fffff71eb7ffee7800c89bd02001f2f796fc9fe5001890f8229e26d214f9fe3f73f6ff5efb001888f99984a142840a1428000003022f21e90b79a8c4c43d1492627fbf97feff5dfbf66003111f3328290a798714bc441e63d216f33690a7867464447e79bf7bebf9ff9ff6003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,46),(2,35)] 0 45 67 0x6711cc223e10a79c473088fa3f484fc932029e505214f18a908787fbffdc7bdf80000003226f28290a7eefd7d97f7e0000000c447d1da423e66875213f9efbff3fefe0000001888f985bef7f6fedee0000003024f88e6111f38290a799c54843c37686221fdfbbfd7fef78000001888f98429e7b7b7feffdff8000003111f331178763ffce7f7fafbc00000191379eff5ffbfd7fe000000c447ce0a429e11c3870a1c380000000c08bccf7dcffdffbff4000006223e6875213f0853cf7beffdffbfb6000006223e695114f338290a79a4f7cffbff7fee00000c447cd162978843d4ea427fbff5feffdffbc00003111f30df9d888fc3ffde5f7fefbcf0000191379a452f1087802de17efcbf9f97fbf00000c093cd37fed68ffbff5c00006223e689114f309a15809bcf7feefdbfbff7e00006223e715210f352290afa914857d1fa427e8ae9310fdffbcf7fef2dfc0001888f9c14853c2bf73e76e6efd8000018127a914857d37fefbdffbff7e80006223e715114f333330bffee9dffbd3e000006241e17feefb3ff7dde00000c09bc88a42bea3d216f51e90b7a652cfbbff71eff8000c447ccc2bf71fb2fcd7e800001890f843870e0c3870e000003022f351e90b7a8f485bd162978e0a66ac148d78280006441ea45215f0df9d888fd47a42de9aff5d44f5febff0003111f33351e90b7a8f485bc88a42be8285211f4d7fbf57fa7fddf8001888f99990f485bce0262be8a31310fdfbbfe7fe7bdffa001888f9c04453cd11f9d884fc37e76223f322290af9114857d4ba421e43d216f0853d4ba421e26d214f12e908789b4853d492627fbf737e77dc5bfe0003111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,46),(2,35)] 0 67 71 0x6bfffdcfbc000000003226f458808f8affcffbff000000000c447ccc4210f476908fcffdfe3fb400000000c447ca0a429e8fd213f7296111f3388e6111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,46),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,46),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed46 : checkOwnerSeed 36 46 = true :=
  Free.cover_seed r36 (by decide) top46

set_option maxHeartbeats 0 in
abbrev top47 : Free.Cover 36 (Cert.seedSt 36 47) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,47),(2,35)] 0 0 25 0x310f0843c210f12490af8421ea31310f0c43c005ffbfe3be7fd0006223e8d9010f3e90003ff7fe77d7fb000c487cd4f2427ea41216f53c909fa2184843d462621ea61210f46c8087a90485bd4c2421e18a7800108221422005000c80006806d1ae5750006243e289211f26e809fa8d4043d1c2021e289211f52090b798c4c43c512423e10b79a84453d000000000000020000640007fdee97c72a4003121f52090b7a8c4c43d48242dea31310f5189887a8c4c43cc00004000000000000640003d53f8ff7bec003121f45309087ab5404fc30000fefe6bfbede001913789c4853c0003ebef3fefbd8006223e445014f0053d462621e860000fdff9fb3eec003111f452098a78984843d462621e008791c4853c972029ea31310f085bc0000008080100200064000064ab9bd7b2c003121f085bd4aa027e445014f554809fa124857c216f3085bc000000800020000006400003dba9fe7ca4003121f451898878984843d492627e445013f15608087a924c4fc0000000000008000064000015d78f77bcc003121f552809f8984843cc118800001bff3fe7ed0006243ea31310f22280a78924857c010f53890a7800000000008000000c800000bf73fa7fc8006243e18879892c4053d572021e1887989e484fc0000000400800400064000001dd9eb57c0003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,47),(2,35)] 0 25 36 0x478908f99990485bc37afffedfc5fffda0019137a124857cc8242de10a7a984843ccaa423e08a79954847cffdefbbf1a6df98006223e66261210f32090b79924857d0c8242de641314f31c88a79fbbef7ee5f9ff9000c447ccc3788a221f087fedabfdb5ff800006049ea49215f5309087a2984843d4c2421e641216f5309087842be649313f0c000019fbb7efdd8006245e279213f1dd77ef7cdd2762001888f9861f6efdfbd5ee000003222f0c37fff9ffb9fffe8006447ea61210f5309087990485bcc8242de8a49215f40fb7fe77ced3fb6001888f8b44c163f5b5fada0000006447e66861210f3480909fa984843d4c2421e641216f48098afa0421e631310f407c6aebb4f79fe6001888f999990485bd4c2421e471214f53890a799e4c5bc89242be271214f302d7feafcf39f76001888f998429e10af800400001006004000c805ddfbff3b4fdd8006243e6a71214f52090b7a984843c300fffedfc5effda0019137910485bc3000a942a44a952a0018117a8c4c43c000080020000000006401ef39be97d7fec003121f352280879124857d4c2421e441216f52490afa984843c3000006136093844001910f802000000010100000c800dffbf6370f7d8006243e861210f53c909f9a90485bd4c2421e441216f53090878984843c0000104000000000064004f71df8f77fec003121f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,47),(2,35)] 0 36 44 0x48c9087a464843cc27c62124f52090b7a984843d4e2429e877f6efddf9fb3fec003111f480909f99984f4bc249e13060c103060c180000c08bc27df9eeb72df7e7a0018127a924857d48242de849215f0ffd7fdbdebaffb7800644de1c6311107910485bd4c2421e8897f6b752a1bc7fec003111f330b397f636facc0000006249e1fffbff74f7f7800000c89bccc23264c893264c9920018117a90485bc2a142840a042850a001891787fbfffdf79effff4003223f433c98b79924857c215f3524989fd7bbaf6ca7f9f39000c447ccccc3807a223f30e3188883d48242de17f1f7f62e7fc7df000c093c89242be1c6311107910485bd4c2421e8641216f43bc7eae9c7bbdf6001888f9424853ccccd0ce2429e261210f44bcf7fefecff9fb4001888f9a464843cc3ffff9e776fff7c00019137867bfffdf8d7fffbc003226f42490afa1124857c210f13890a7cffbef7ea7f4ffb000c447d212429e661c6311107990485bd4c2421ea61210f53090879924453eff5bfbfe3defdd8006223e919210f458c62210f30ffffe79df3ffdf0000644de1ffefff3fe3ffdff000c887c8e11c8853d48242de441216f530908799c4853c4c2421f7fe7bcbb93f7fec003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,47),(2,35)] 0 44 56 0x61fd6f7f6ff2fe000000c89bcc3807a223f35309087dfeb777fe7fdf00000c447ccd14a02de158b122458316280000c08bd5a2627f7feefddf9ff7e00003111f3338c90878ab4fffdefbb7bfbc00000644de1c6311107a5bbbdf7fe7fdfc0000c447c8cc3ffffd8fbefffb800019137a924857c2fb9ede73cfee7800018127aba4c43effd76b7f3feff00006223e709214f30bfed3bbda3fe0000006049e6a41216f22490af8718c4441ea41216f44749887a984843d2dedfbbf6372f780006223e615ab56a55a356000000c48bc2eef776bbaddd000001890f9a90485bd48242de1f7ffb377e7ff6e8000c89bc89242bea41216f53090879dff3d877e3ddff8000c447ce22229e6889211f0a21e8493d48242de449215f12490afaba4c43d2ef5febfe3beffc0006223e666919210f3352090b7a247dbfe7fe77dffa000c447ccccccd48242de152a54a152254a95000c08bc3feecfe5d8ffbb3e0018127a984843d4e2429ea41216f15098b789c4853d0216f5189887a43bbff3ba5f1ea9000c447cccc3807a223f344788a211f352090b7a90485bd48242dea41216f530908786002fed5bdd57db8003226f3bac5ea9fc7fbff6001888f999a90485bd48242de1373db96dc76e7b7000c087c3003ffede6bfbfde0019137a984843c4e2429e7feff5b79ff7dec003111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,47),(2,35)] 0 56 71 0x30047c210f33fd7feffc000000001888f9877fffb9f79000000003226f7492111f48c9087a464843cca02427e73f6efdff9800000003111f48c9087a464843cca32421e501213f28080a7a40484fceafdef8ef3800000006223e610a78021e00b78429e10a7dbbbff6fa780000000c447cd212429e6719210f28490a79c64843eef9fbbbf3e00000006223e709214f33bdf7feffcfc0000001888f9a464843cca32421e19e7fff7e35f0000000c89bce7bdf7bf73f80000006223e6901213f28c908787be7efdfb97e0000003222fb777feffcff0000001888fa464843d232421e1ffdfcf3bf7fc000000c89bc268b2026f47080b799dfdbef2fe6fc000000c447cd4a229e889211f33480909f9dfebff7fe3bc000000c447ce12429e6158b162458316000000c08bc214f3bfe7feffcfda000001888f9a464843cc9b218053cd0efddf7bff3fcc000006223e719210f0e3188883cd0f2427f7fe7fdff9ff7000003111f44a88a787bf6afdfbd7ee000003222f16080b784eccc047e677febfcef9ff7800003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,47),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,47),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed47 : checkOwnerSeed 36 47 = true :=
  Free.cover_seed r36 (by decide) top47

set_option maxHeartbeats 0 in
abbrev top48 : Free.Cover 36 (Cert.seedSt 36 48) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,48),(2,35)] 0 0 26 0x211f0843c210f357498878421e10b7a000018801040000000c800bd337e3dcf6b0006243ea59211f0c007bf7ef9fb77e0006445ea75214f0857c0040000100200600064001f7bf75fcbdc8003121f333352c908fa934857d4b2623ea4d215f52690af86001dfa6f9fcdf78003024f0c003fb66fb57b6e000644dea45216f52c988fa964c47d47a021ea59211f23a90a7a910007bcfff7bf7ee000c053d4b2623e8a45216f400000020440881000190000a00301bb096000c487c311f0c47d48a42de10af800080002004008000c8001bf7feb795bb0006243ea4d215f23a90a7b63d10001baefd7bbdd6000c487d4fa427ea45216f22680a7a934857d5a2627e00001002801002000320001e57e2ff796c001890f9124053c96a029e10af88aa331887800000080008014000c80003f7bebf9fa10006243ea41314f52c988fa904c53c00000001202004000640000fbcf4fef6d8003121f22098a7842de10b78429e441314f524989f80001efcd7dbfd6000c447c314f52290b79124c4fc892627e265210f0c53c00000020000020000640000396f5fefe90003121f524989fa964c47d4b2623ea59211f22098a7aab404fd492627e10b78000025fc7fbed6000c447c4ea429e00a7842bea41314f0000000046080100019000002fdd4dbf70000c487d4a2027e441314f22098a7a964c47c0000000082040000064000003ff1cedfd0003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,48),(2,35)] 0 26 38 0xcccd48a42de675214f457a5a211f0843d482629efbdbfbff1fa7fd8003111f3332690afa994843d48a42de1ffffbe77c7ff7ce000c89bd5d2621ea45216f5329087a3ff7fafb47fbcf6000c447cccd1ea423ea65210f52690afa994843cd10f5bff7fe9e9ff90006223e6a65210f5329087a994843cc8a42de475214f33a90a7a291485bccffbdf776abd3fb0006223e6a65210f32290b78411a3428d1a34688003022f5329087a9d4853c210f4341deffddfadb3ee8001888f9861ed3fbffdde4000003226f332290b7991485bd4ca421ea65210f23a90a7a21904c53c1fbdf1fc3bdffa0006223e668f5211f30c1df9f7ef9dbf400006445e6645216f52290b7a934857cc8a42de901315f4749887a203479cdf17abff6000c447c214f30853c214f0853c872427e19f1d111f8421e08a7a924c4fcc82629e07cffbf74d66fc8003111f353e909fa1f484fd1d2621ea65210f53290878603ffc3ffc3bff18003023f474988799af4453c000100000000000006402d77bd7578ffd8003121f331329087aba4c43d11003bff7feb79dfa0006223e8d1313f3345749887a91485bc2007f75fbafd5fec001810faad4453c0080000002000000064000ffa7d5eeffd8003121f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,48),(2,35)] 0 38 49 0xccc28472124f35329087a994843d148a42de10afa3fd77e7fd6f2f76000c447d1ea423e172e5ca97265c000000c48bd49a42bea45216f0ffaffb57fb5ff6f000644dea65210f5329087a291485bd11ffbdd57ebddeeb0006223e8f5211f0bdffb66dfbc0000000624de6666a45216f5329087a91485bd48a42dea45216f5329087aba4c43d49a42be88ed4fca7c5fef6d8003111f3333330bfdf7f73ebff7df0006049e1eddffeefd3bfffe000c09bd14ca421e8a41314f40c000037739fffeb000644de8ddd9fb9f5fcfd08003111f33081980c4062033010006243ea65210f33a90a7aba4c43d11ffbff7beaddffa0006223e70d214f35329087a91485bd48a42de10a7a994843d492627effdffbe35f6ffd8003111f33347a908fa91485bd48a42dea45216f52290b7a91485bccea429e8a59114f52c988fbaf7ee59d7fbfb4000c447ccd1ea423e666173e78e3cf1e7ce0000c487c3bf7ef5f9e7efdf00019117a91485bcc9a42be1696f4a7a53d2de8000c487d4ca421e8888ef97297b1fefb58003111f482909f99abd4847cd4ca421ea65210f0cfaffb7fba5ff6f000644dea45216f0853d0215f452098a797f77efd54dbf74000c447cc214f3532908799a91485bd48a42dea45216f352290b7862de8188fa934453d4b2623e88cfdabaee5fe2f80003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,48),(2,35)] 0 49 71 0x120a427e66efdffbff4000000003111f3347a908f99ff7fef7d400000000c447ccd1ea423ebfdffbff5800000003111f0853ccdbfbff7feb800000006223e666efdffbff5e00000003111f343e909f9a3d4847d0fa427e8f5211f7bcfd5ffaf80000001888fa41484fd5ea423e68f5211f7deffdffabc0000001888fa434853cc2feaffdf5efe000000181279bf77fefed7f0000000c447cccdfdbff7febfc0000006223e6666ff5ffbff5fe0000003111f3347a908f99bfe7feefd7fa000000c447ccccdfdbff7febfd8000006223e6185235e0a66bc000000c883cccdff1ff7febfdc000006223e6a65210f09a346851a3468000006045e61087bff5feffd7f9c00000c447cc3ff69fdffeef20000019137a194843cc25fbce9f7cd7ec0000181279bff6feff87fbe00000c447ccd1ea423e612c583062c58b100000c08bd4ca421ea65210f7f8e7dffaff7e00001888f9a994843cd1209f884fcd15e968847d5a2627effcefbf74fefe00003111f2330ffffea7dfbffdc0000644de00b7a994843d4ca421e11ff7c6fef0ffdc0000c093d4ca421efddf5bd757eff00003111f337a908f998994843d5d2621e87fdfbbff5beef80003111f330bfebfb7ffbd6000000604de666a65210f52290b7a91485bc2a2fd05e8af45fa0001810fa91485bc3007dedfeeef77e0001911fbec3f69f57bbff0000c447ccccd1ea423ea65210f0ffffe47dfbffdc0000644dea65210f52690afa994843cd4ca421ea45216f4444576f44df8f77da0001888f999a994843c3dffed9fbaffdbb8001913787fd7fd3ff5affb70003226f53a90a7a042be88dfdf73f75fcfdc0003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,48),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,48),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed48 : checkOwnerSeed 36 48 = true :=
  Free.cover_seed r36 (by decide) top48

set_option maxHeartbeats 0 in
abbrev top49 : Free.Cover 36 (Cert.seedSt 36 49) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,49),(2,35)] 0 0 28 0x11d2621e291211f525e2009fbbfb6feefd8001890faa0484fcd49242de10878421e10878421e8e9310f0843c210f0c53c0040000000000000064001fd6de9d4ffb0003121f314a98b7aba4c43c8f2429eae9310f53c90a7aac4453d00000002000801000064003ff7aecf97c30003121f46098978ab4457c55a22be4e9310f0457c433642021f127080878aad4053c40010241d002068000640015c58016ab8b0003027f4728087a221d10007bdfdb3f77e8000c487cd49242dee52c40007f5de1fdefb0003121f56c98a78a24c43d4d2421e00000009002004000320002fafb6febbd8001890f842be49d316f0857c00020002004008000640002f7eecf9fbb0003121f53c90a7a92485bc8aa029e00a7aac404fc314f000000010000000001900007d3e37f7f6c000c487d5a2627e0087ac35100003defb7f3f8c000c487c300003af86f7ff180019137886000076fbdfdf770003024f22098a7a924c4fc0000000100000000064000077fe5ddbf30003121f0c53c314f0c53c992029e218a78627e0000008000020000032000013bd6eaef58001890f99104c53c95a029e279214f0c53c0000008000800000064000017bedf9b790003121f524989f9104c53c310f0c53c00000100020400000640000077ed6ddfa0003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,49),(2,35)] 0 28 39 0x308a0a040502800000006047e17f6d7deda7fc000000c093ccca242be689edbbb7fedfdff30003111f3330df248887d49242dea49216f3349087a9a4843d4d2421e8180000dff57bffe8000c483fdc7feafcbeaff60006223e66a69210f30fdfa7efdb37ec000006447e161c3850e0438700000c08bd4d2421e649216f52890af992485bd5d2621ea69210f4ef4bb8ef4febfd8001888f999944857cc9242dea69210f57498878421e8ffb7f7fe0fcffb0003111f352890af9944857d4d2421e649216f32490b798e4453cff7fcffda7b7f60006223e6a69210f52490b791e4853d49242dea49216f474988798f484fd07f7feebd33b7f60006223e6890904427ea69210f52490b7a9a4843c8f2429ea69210f52490b7841bff75ff9cffdf0003023f34749887ab04c47d0314f0f9f8bfb0eee758001888f9998429ea49216f0853d20262be10a7a2016ffdeb37a7fec000c447ccd4d2421ea69210f35349087a944857d4d2421e6a69210f52490b7880007f6bbde577f0003024f150723000012080d0090000190001f0b2b04f958000c4d7c216f3400cdd9df67afb48001888f991e4853c87a427ea51215f52490b7a924c4fc000800000010000006403bbf7fedb93fb0003121f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,49),(2,35)] 0 39 50 0xc275ab295d6aeb500001890fa92485bd49242dea69210f444ffdf79fb67effd0001888f99a92485bcd49242de451215f44ffdbfaef0feffd8001888f9a9a4843cc2826e124f53490879944857d4d2421e68a69210f4ff92fa7b6febfd8001888f83ff8fb771d7f8000003024f335349087a9a4843c37ffef99fe7fdf380019137a2ba4c43d3ff75eedd9f3ff60006223e6851215f52890afa9a4843d49242de157ffbdefa7ff7fc000c09bc300fffa8befed1780018907a92485bd14d2421ea49216f0c53fff7f8f35bfb4b60006223e6666a69210f3452490b7a23bebfde7b7f3fcc000c447ccd4a242be0ef7dddebb3bdf74000c093d4d2421ea49216f0c03ffc7dfa3bff00006447e65d114f524989fffafddfb9776fec000c447cccd4d2421ea69210f52490b7a9a4843d4d2421ea49216f52490b7a9a4843d0216f0c53eff7acee5babbd60006223e666a69210f3353490879a9a4843d1110502427e7bbaf7badf9b790003111f333087fe3ef1bb8ffc60006043e12845402a11508a8000c487d49242de679214f35098b7a3a4c43d0215f0c53c502427ff6bff7ec9f93b90003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,49),(2,35)] 0 50 71 0x484909f9bc4d088fa42484fca22429e77fbff77ed000000003111f33789a111f30dbeffebf9b80000000644def134223e66f134223e66f134223e2e53fcd3fbffedc000000191379bc4d088f85fdb5f7b69fc0000003024f3789a111f448908f99ffaffdffb7f0000000c447d4d2421e1fbd4fdfb76fc000000c88fd12120884fd0d2421e62c1311fff9bb9ff6fe8000001888f89a4843c2f7d9baff27dc0000018127aa0484ffff3feffdbfb0000006223e66869210f3ffcffbff6bee000001888f99a9a4843cfff5feffdb7bc000006223e61c241111fa3a4c43fff6feffdbfbe000006223e890904427e869210f30e120888fcc522423ea79214fffddfbfb4fee400001888f985fd7df7afdff5c00003024f0bf2dbee5bbfcb000006049e122fd15e8b745f00000c087c502427fffbdf7bcdfdfc00003111f35349087a9a4843ccd502427fffbee7bedfdf600003111f30bc6fe67f3bf00000006243e66451215f484909fa944857d149242dff3bb77fedbd3f00003111f33352490b787fffea7d7dffdc80003226f0ba3df6bbd07bef0000624de8a49216ff79f9bfb6feefc0001888f870904447e66269210f52490b7a92485bd4d2421ea51215f52490b7a9a4843c314fff8feb6f4eaffc0001888f9985c387061c1870e00003022f5349087a9a4843c26fdf91fbe3bf7e00018127a92485bd1104d2421e9fdbfe7aecf9fc20003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,49),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,49),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed49 : checkOwnerSeed 36 49 = true :=
  Free.cover_seed r36 (by decide) top49

set_option maxHeartbeats 0 in
abbrev top50 : Free.Cover 36 (Cert.seedSt 36 50) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,50),(2,35)] 0 0 29 0x335369087a199f4853c06ffdffb9f77e80006223e895211f0843d1d2621e10879a0629e017feffddd1ff20003111f44a908f8629ea4d216f474988791f4853d4fa429e26d210f55a88a7a000000800000000000c800fdcb7bbf5f680006243e87d214f52690b7a3a4c43d4aa42beae9310f0853d49a42deae9310f14a908f842be8818a7800400000004400000c800cfdf93ba44640006243ea85213f52690b7a93485bc8b2029ea4d216f14a908f800080008010020000c800739be3bd77ec0006243e6a3d010f55e809f8421e00000002004008000320007f7fe6f4efb0001890f9a9f4853d582623eac1311f560988f800000008010230000c8000fdefbbe7c840006243e10af842bebd4c40007e9f5dbbf760003121f52690b79314053d71e880007ddfbb57f6c0006243e18a7842de259013f52a809f842de60000420000010000032000052fe6fdf6b0001890f8a904c53c215f000000010028040001900003bff73cbd98000c487c882629e00a79104c53c4882629e80000002000200400032000037eecacdf90001890f89f4853d492627ea49313f142909fa924c4fc000000100004000006400002fb5dfbcf20003121f13e90a79104c53d56a027e600000ffddbbff40003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,50),(2,35)] 0 29 40 0x666a6d210f536908787fffae77ddff7c00003226f5369087a954857ccda421ea6d210f52690b7a2944453d1176f4cdf9b77dac0006223e6a6d210f52690b787fffdcfbcdffb9e0003226f5369087a954857c210f0857cd3deffddf9bb3ee80006223e66fd211f35369087a9b4843cc9a42de10a7a9b4843c215f32488a79924453efeefdfba9b7ee80006223e10b162858a160000000c08bd4aa42be64d216f09abff957f36affc0006049ea6d210f32690b7a9b4843d5d2621e810b7a7fdeebbf46ef758000c447ccccd4da421ea6d210f536908799b4843d49a42de61bd7fdbffd2ffb78000c89bcd111f6371d7a9f7b6c0006223e6a6d210f32690b7993485bc214f53690879b44453cfeffdf9bab7fec0006223e6a6d210f09e1a808fd53202de47d214f0c0003020020400c0006249e10af9b34453c314f1fbef7eeed9fb90001888f861f7fefe79df0000003226f30853c214f5369087a9b4843c214f440853c3ef7c7f1bb7fe80006223e6a4d216f5369087a9f4853d20262bea4d216f52690b7a9b4843d11d2621e80f7eafed46bbf60003111f33352690b7a9b4843d49a42dea4d216f48098afa9b4843c8fa429ea6d210f474988789b4843c4da421e053f2bf15f3db60003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,50),(2,35)] 0 40 51 0x6622c14422de617ffef8f8f7ffe00000c49bcd49a42dea4d216f52a90afa93485bd4da421ea4d216f44fa3ce2f8ef5ffb0001888f999a954857d49a42de47d214f40843d3dedfd7f9bd3fec0006223e6666617e7ffb4ff7f9ff8000c093c3e1c3860e0c3870000181178605f9adcd5e6bf20003221f4452a90afa904c53d12eecfdafbbe7e840006223e6905114f3335369087a93485bd49a42de1ffff73af77fee78000c89bd49a42de89ec3fe8f5dbbff60003111f35369087a9b4843cd49a42de1f7fffbdfd5fffe8000c88fcd3feff5ed8bf7fec0006223e61bf4b110f99984ffdeedb9dfbfe00003126f08e9d3074e9d3a700006245ea4d216f52a90af85c6be25b18f8d7c0003021f5369087a93485bd10f7cb94b79bf7dac0006223e6615ccce27733b9800000c487cd4da421ea6d210f340857d3faefdfbb9e5eec0006223e608a7984f0d4047ea4d216f0b3ef9d7cf3e7df00006243ea4d216f52690b79a24c5bd11482629e97f3fefcd959bf20003111f352a90afa9b4843c3fffee7daeffdcf000191378403ffefa7dfbf4e0003120f3749887a9b4843c34a62221fffbfd7daefde7b0001888f985bf3be7e35ef0000003024f332a90af87fffbe37bdff7ce0003226f5369087a9b4843d4da421e88ff776bf1df3ff60003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,50),(2,35)] 0 51 71 0xcdea78447c214f311486909fdf9fabff7400000000c447cd142027e7bf77effdd800000003111f3442909f99454853fbeffdfbb3800000006223e66f53c223e61bf4b110fbd4f088f985fa7eefcfdf80000003024f3fdbf77feefc0000001888f987fdfdcfbddfc0000003226f3febff7feefc0000001888f870d0c447ea6d210f3ff3ff7feefd0000001888f85d77feaffdf50000003024f33ffbff77eefd8000001888fa9b4843d4da421e6177effbebe7fe000000c09bd10a427fff3deffd9fb8000003111f343690879a13f31108f9ffd7fbbf57ef000000c447cd4da421e6a6d210fffb7f7eeefdf000001888f9a9b4843c2786a023f08660013001980000006047e885213f0c03efdffebf76000006443fff75efdddf3f000003111f3087ce3c71f38e0000006243ea6d210f22a90af84ddf3cbbedb77800003024f4dfbdf7fc6fdfc00001888f9a1b4843d562b488660013001980000006047e455215f486909faa1484fd1d2621fff6deffcd7b7c00003111f0453ccccd49a42dea6d210f52690b7a93485bd49a42dea6d210f0ffefdddbebdff80000644dead1313f47498878629fb53e2bf15fbda00003111f335369087ab64c53d3fefedffb9f77e00006223e6617dcfea7f73f8000000c487d4da421ea55215f53690879a7adfebff774ffc0000c447ccd4da421ea4d216f52690b7a93485bd49a42dea4d216f53e90a789b4843c4da421faf7ec5bddfbfb40003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,50),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,50),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed50 : checkOwnerSeed 36 50 = true :=
  Free.cover_seed r36 (by decide) top50

set_option maxHeartbeats 0 in
abbrev top51 : Free.Cover 36 (Cert.seedSt 36 51) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 0 24 0x86000e9dfbd7eddc0003023f25488af8889114053d57a029e2a9115f152098afa924c53c000b808294130000064001a19b00434700003027f568989f8629ea51216f0857c300010a084042020001910f89c4843c34446223f55c809f842be10af888800035fff3fbbb0000cc43c0000288014201000064000aca9b944e640003121f54090a79164053d4ba027eabd013f55c809fab44c4fc0009082130200000064000353e3466f6c0003121f524989f842de271210f24090a79154053c214f55e809f9304053c216f568989f8a04853c0001012504900000064000316495833a80003121f32890b7a060001dffd5fff8c0003024f138908792d4053c0000041a890520000640001ccf0936d4c0003121f4568989fab44c4fc8aa029ea59013f1268989fa94485bd482629e271210f000001402c0980000190000171c60cb290000c487d1482629e289213f14e98b788029e441314f56880878a2484fc215f14e98b7800004040088010000c8000013d638adc00006243e281214f0c53d0314f224989f8629eab9010f0c53c0000100e0f00e000064000010f8d064880003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 24 29 0x210f511017f2fffe7d000000198a79aa2484fc210f32c90af8421e881214f0843ccb242be1b537010f8421e10878603fbc3ff5c3fec0003024f474988784001edeffd7bdfc0003026f13a98b7a19d4c5bd57a229e80000800002000800032006a8a3daa9c200001890fab44c4fd1512427ea49313f0d3198887c4e2421e4f5013f5389087a94485bc300efe7ddeeebbe00018127a94485bd1d2621ea51216f52890b78600a193d4125a840003224f52890b7a94485bd5a2627ea71210f00080040200400000190039a384a444fa0000c487c55d2621e224e9310f0c01fb9aff3bdfe8000624bea71014f274988788b14443d5d2621e00b78a02a8bc04be00120041422400000320050aa9f48a1540001813fa0629ea99211f0c5bc014f5389087a94485bd5c2021e299211f14c908fa94485bd4e2421e299211f524989f800410231020040000c800cd1c252227d00006243e281214f4749887a924c4fd4e2421ea71210f5228087802de1800ff2fff75eff0000c093d1d2621ea51216f0c0003bf7ebdf3b00006445ead1313f40c53c00440501100600000640015147b5538400003121f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 29 33 0xc214f0853ccc214f087dff3bffb3fef0000604de10a78429e10a78429ea51216f0c7bbf9f77b3eef80006049ea51216f0853c214f0853d60262bea6d884629e08a7a20429e169f16495833e80003111f08193224c99000000006045ea71210f35389087a9c4843d4e2421ea51216f5389087a94485bd4a242dea59215f24090a792b92f009f861fffdfcf1dffbc0003226f52890b78602cfd67e91759c0003221f44749887a294485bd4e2421e88ac9114f32098a7a03bba406e542220000c447cd112427e889213f344090a7860092849404a1200003121f52890b7a404c57d4a242dea51216f24090a78a5405bd4e2421ea51216f53890878603be9df4ce277c0003221f5389087a22b14453cc82629e80a9aca9b944e640003111f0c57c3004a0f59841000000191079a9c4843d4a242de901315f52890b784d4dc043e901315f48098afa9c4843d4a242de1013e74f9f3c7cf0000c08bc214f48098afa94485bd4a242de8888802fbd3d00967080003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 33 38 0x666661a7a864f50498000000c893cd4e2421ea71210f52890b7994485bccb242be651216f0ffeefbde6bddff8000604de659215f32c90af86e094249e1a223111fa194485bc215f44467768d4ad9c740001888f99a2404d108fa424fd5bdbb7f2bf800000644de659215f52890b7a9c4843c27c62024f32890b7a9c4843c3deffebe18dffd6000191379964857ccb242be901315f44085bd0114fdb6faea0c7be520001888f98427e6661bdbbf7efd3b8000000c88bd222427ea59215f488909f994485bd222427e651216f09cfbf3b0f9f7ef8000624de651216f32890b7a94485bc25ebd6af5e3d7ae000181179204853d4e2421ea59215f0853d20262be651216f4749887a21b54453d1482629e14705c71832ca40003111f335389087999964857cca242dea51216f32890b784f0b4049e11bffd7fef5f7ff0000c087c23ff7cffeebffde00018127a9c4843d4a242de10f7ff7ef74ffff0000c09bc303fde1ffaa3ff6000181279964857d4a242de886cb3ccf0936d6c0003111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 38 42 0xccc2ff7eebfbeef00000018137999964857d4e2421ea51216f52890b784f4dc047ea51216f0f3fde3f663fbcf8000624de1ffbff76d777fee0000c89bd4a242dea51216f0d111888fc902429ea71210f040fcf37e9aeff380006049e8a71210f14c908fa94485bd112f0e4af22908c980006223e666661d7bee6dea7f8000000c89bcd4e2421e671210f52890b7a94485bd4b242bea51216f52c90afa9c4843d0b242be181a3468c1214680000c88bd5d2621e1a223111fa94485bd1482629e18a7a33bb46a56ce3a0000c447ccccd132423e1c445111f9a9c4843d4b242bea59215f5389087a94485bd4a242de17ffcf7fe77ff3f0000c08fd4a242dea71210f0c0ffeb73bbefde8000624de88e9310f452890b7a22904c53d304faaec0be18c80006223e6666108f854a950a548940000003022f353890879964857d4b242bea71210f32890b7994485bc2ff7befbd6fdefe0001811f994485bd20262be659215f538908786888c447e8e9310f360988f994485bd0512427f827d57625f0c640003111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 42 46 0xc2fae7e73fa980000001890f99c4843ccc2806a124f0a01a8493d4a242de671210f5389087a94485bc2ffebefb5effafe0001811fa94485bd4a242de10a7a94485bd4b242be701315f0c05ffba7fbb7f70000644de8a51216f4524989ff5a7c592560cfa0000c447ccccd4e2421e66a59215f32890b7a94485bd4a242de0f7e776ece7df9d0000c093c1ffffcf9defffbe0001813783ffab5fb54ffeac0003024f5389087a94485bd4e2421e13f3309279c04c57d4b242be8e9310f443659e65849b6b60001888fa3c4453c444a12221e6d9315f09f188497d4ca021e0ffc7f637f1ff8f0000c08bc462a02de6f5010f18098b78c04c5bcdb2021e651110f45609897a2904c57c56a02de0000004000000000032b97aacc562f5580001813f9858fbcdde7ce00000003121f37a88a7859fbcdde7cf38000003121f33332890b7a9c4843d4a242dea51216f52c90af837d9fcfa3ddf67c0003024f5389087a94485bd4e2421ea51216f0de978493d1d2621e65d114f0857d4ba229e88ee8989eb1c56e00003111f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 46 50 0x1999a1c4843c2547e126f352c90afa94485bd4b242bea59215f0858b122c58b16280006045ea71210f52c90af87fff3d7f9dffcfc0003023f5389087a9c4843d4e2421e180ffe0dff55bff0000c093d1d2621ea59215f4452890b7aab425189fab44c4fd0314f586a8a3daa9c200001888f999a264847cdea5fe7fd3ff9fe0000003121f35389087a9c4843d4a242de1ffbdf6def7ef7f0000c08fd4a242dea51216f5389087a94485bc224488122448912000181178429ea51216f0c03283566107ac80006441e8299211f52c988fa0a04853c4440001a7ff9fdfd80006621ea51216f957de9e804b3840001888fa464853ccc3fb4feeffe79000000191378508e4249e617b6ed37ed3f6c00000c487c28472124f52890b787bfffd9cf5fffbc0003226f52890b7a94485bd4a242de1ffffe772f7ffcf0000c09bc4e2421ea51216f538908798983fbf77ff7aeff0000cc43c303dfeefbe7bffe00018137a9c4843d114a242de18000251d20e9430000c887d2b5359137289cc80006223e505114f48288a798504dc249e66617ffeb73ef7fd600000c49bd4e2421ea51216f32890b7a94485bd4b242bea51216f0dbbbf3d73377ef8000624dea51216f0c0fcf35f9aeff380006049e1087a0a04853c4e2421e281214f568989f8629f66c3864b5f2b480003111f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 50 55 0x666899211f0bf1ddbfffa78000000624de6a71210f52890b7a9c4843d4a242de1b1570137a94485bd4a242dea71210f52890b784f67edfffccffe00003026f0853d4a242de1806507acc20f580000c883d5a2627ea51216f444957d69e804b3800001888f9999a1c4843c2a54a852a44a000000181179a964857d4a242de859215f52890b785eeff5ddfdfbbf00003024f53890879164857c2f7dfaefde7efb80001810fa9c4843d4e2421ea71210f41103f7afefefbfd800019887a23a4c43d112427e279310f456c98a78a74c5bd61aa28f6aa70800006223e66617fbf67d7f7f8000000c49bcc3ff7bcedfeeff800001913784a952854a952a400003022f0f7fff1fff9fffe00006447e271210f52890b7a95405bd4e2421ea51216f0ffbdb3e37b7b670000624dea51216f5389087a9c4843d4a242dea51216f0c0f133ef79e2670000644dea51216f5389087a2924c4fc313fe97347094889f40001888f9998514fc249e62892fffbe5ffe7eb8000018907871114447e15eff236fb5fe560000c49bd4e2421ea51216f35c80b7a9c4843d4a242de1f7fdf3fef5ff7e0000c08fd4a242dea71210f5389087a94485bd4a242de180a081042001410000c887d5d2621ea71210f452890b7ab44c4fc4e2421fd2e68e129113e80003111f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 55 62 0x3fb37efdfaf70000001911789c4843c8da027e17ed7b7daf7f8000000c093d12222884fd112427e889213f43890878c04c57d132423ffe7edfb9d850000003111f0b162c18b12000000006045e15fabd7f7b770000000c09bc2f59feeb7efd4000001812785ee9f56fb97d8000003021f538908784079b8ff7df30000003126ff75feff5afbc000001888f8429e489213f0fed9fbf7ebdc0000006445e271210f0bfb3f9bfe9ff0000006043ea71210f0ffdbfbb7bbbf800000644de10a7a404c57d7cbfbbf3b6f8000006223ea71210f0bff8fbfc7bfe0000006047e17bebd77ef3f7800000c087c2ff76cfeecbfd0000018127a1c4843c21ef7efdeedff00000181379364c53ffddfbfe1b6fc000006223e899114f5389087985feb71fd7c7fa000003024f09529809bd4e2421ea71210f538908787faf7debbd5ff000003026f52c90afac04c57d51b208c53c532423ff6b71e5bde37000003111f16888b786d16c44de61fda277fef3c0000000c89bccd4e2421e17dfe97bff3f7e00000c093d4b242be17ed6b7daf7fb400000c093c582607e39bfcd77f800003024f4414090a7d9b2e7b6f7cae00000c447ce32429e66691114f08306081830600000006245e616e7e75cfd7b9e00000c093c3fff66ffdefedc000019137a94485bd4ca021ea51216f52890b7a94485bc3952a44a942a54000018117a9c4843d4a242dea71210f544909f8603bc9df4cf27400003221f454090a7842be95a98ca9b944e400003111f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,51),(2,35)] 0 62 71 0x214f310853ca22427ef6ff1ffbc000000003111f30e222888fca32429e1ddfbf7ef5400000000c88befdffbfe3a000000006223e10a7aa2484fc016f3444909fafbff77e7600000000c447c2e7ebecfd6e00000001812785dedfdf6fdc00000003023f256809fa3b404fc2aecfe7d9ee000000018127f3aff7faf700000000c447c2f77eebffee00000001813785eddf5fbbce00000003024f47c80a79fbb7f7f6f780000000c447c3fb7dcfbfef80000001913784913244c99300000003022f7ca2111f0bd5febabf9f00000006049e17e77f7eef7e0000000c093cff5ffbff7be00000006223e899211f0a912a14a91280000006045e871210f0bf9efbef7bf00000006047e901315ffc7eeffdefa0000001888f9885e4ef0f795bc0000003021f53890878a2484fd512427fbeffd7fb5f20000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,51),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,51),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed51 : checkOwnerSeed 36 51 = true :=
  Free.cover_seed r36 (by decide) top51

set_option maxHeartbeats 0 in
abbrev top52 : Free.Cover 36 (Cert.seedSt 36 52) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,52),(2,35)] 0 0 32 0x43a9087a1d4843cd492427ea55216f0c2ffb6fff1bf6f0000644dea49213f524909fa95485bd492427e901315f40ebb89ebec7fec0001888f99a95485bca0262be1087a1b64c53d492627e805ffbdf7de5d980003111f30843d492427e2b5016f22e90af8604d782998e05300003220f455e80b7ab04453d492627e05f7bf76de7d180003111f3524989fbc631006fedddf7aff60000c487cd50a429ea75210f26c98a7a95485bd5d2621ea49313f52a90b7ab94043d5d2621eae9310f5749887a924c4fd0000020220400100006401d7ac660c5ad00003121f084fd492600fb9ffddfeee80003223f524909f98423e6a49213f0001000000008000019001f65fd77bbb60000c487d492627e600a79ab64c53c00ff77efadefb00006223e645d215f52a90b7aba4c43d10007f7fee3df7a00006223e10af842be10af9324053d492627e0000202801002000032000fcdcaee7ee80001890fa924c4fd14da027ea49313f00001004008010000190003e3adf7bfb40000c487c213f524989f842dea49313f085bc000040100a00400006400051fe7dab7580003121f524989f914800077fe7bdff200006243ea49313f53a9087a9d4843c9b2629e000000000a0000000320000defbea6fec0001890f8427e652000059f8ef5be40001890f8400003df75efc500003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,52),(2,35)] 0 32 44 0x110a429e6a55216f32e90af99214853d4aa42dea49213f4524909fa6f7fecf477adf60000c447ccccba42be16bfb4fd8f6d7f60000c487d4aa42de685214f34290a7a404c57d13f9ff7dcd95ff900006223e666655216f34290a79a14853c27a6e023f52a90b7a92484fccea421e8a49313ffcbe1fcbed7bec0001888f999a14853ccea421ea55216f337498879924c4fd3cbff7fe6bdfb300006223e66a75210f458a4a213f32e90afa404c57c210f36c98a7a924c4fd492427e89adffbff4de7d080003111f348a909f995485bc90a429ea5d215f09c938493d0ffbf77fa5bddfb00006223e666655216f0bbdfd6fee3f7bf00006043e65d215f36c98a7a1b64c53cfb9ff7fccbdfab00006223e66915213f48a909f995485bccaa42de1362f01379214853ccba42bea49213f524909f9b64c53d0d3a62dfddf937d39ef3580003111f348a909fa45484fcc8ba42be475210f22e90af995485bc214f53a9087a1b54453d11b9bf7bee0dff000006223e666a55216f524909f845fdebef7d7bfb80003021f0853c9b2629e810a79c7ee7fdf4bdf60000c447d0ea421e6a55216f524909fa95485bd492427e8ad9314f436c98a78427e3dbfbfb7ca8fc80003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,52),(2,35)] 0 44 56 0x333352a90b7a974857d4aa42de10878427e8935fdbdf7de5d800003111f348a909fa45484fc3feff5dbbedffb0000191379174857c3066b414cc70290000191078421e8abd016f52a90b78627ffdf6bf76de7d000003111f333343a9087a95485bc2dffd947baffbe8000181379c04c57d3e37e6eefbdffa00006223e6915213f348a909fa9d4843c90a429e645d215f34524909fbf1f65fd77bfb60000c447ccd4aa42de610a79a5f7feafdf5bff60000c447cccd22a427e11e3c68f1e3c0000000c48bcc8ba42bea55216f524909fa24b3fedfdc7bff40000c447cd0a429ea55216f24290a7a9d4843c8ea421ea55216f524909fa9d4843d1492627ffdff9b95dcffd00003111f3352a90b7a95485bd4aa42de45d215f52a90b79c04c57d492627e9bdff34f7cebfd80003111f3348a909f99a14853d22a427e675210f34290a7a95485bccba42bea55216f3524989fa95485bd3cada3dcfb56fb00006223e66485214f52a90b79974857d5b2629e9ddffbf73deffd00003111f3333a90879a14853ccea421e10a7a92484fccea421e665114f0c00037b5fbdafb00006247fddf7bdb7d4dfd80003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,52),(2,35)] 0 56 71 0x337ea6111f337ea6111f337ea6111f0fb9fd7ff7b80000000644de6fd4c223e6915213f3f6ffdfdbef00000001888fa274847ccfebff7fefbc00000006223ea75210f48a909f8427ff9ffbff7de80000003111f48a909f9214853d49e8447cd4ea421ea75210f53a90879ff3feffdf638000000c447cc5b202de6109fff5feff5f7bc000000c447ccd4ea421e485214ffedfdffbeb7c000001888fa45484fd22a427e67fcdfbff7defc000003111f3348a909f85cf8e3cf3c79e000003021f084ffebdf3fefbdfc000006223e915213f418aa2213f22e90af9174857cd37bef7f6fbd7e000006223e875210f43a90879a45484fd4aa42de9153bffddbfeefff400001911fa45484fd22a427ea55216f084fd20262bffd7313d7daff800003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,52),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,52),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed52 : checkOwnerSeed 36 52 = true :=
  Free.cover_seed r36 (by decide) top52

set_option maxHeartbeats 0 in
abbrev top53 : Free.Cover 36 (Cert.seedSt 36 53) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,53),(2,35)] 0 0 31 0x18421e10878421e2d9314f24490a78421e662a1211f4405ed2ed7ee67d80001888f862be64fd013f28098af8429e901315f414490a7a00fbdfbbf34dec0000c447cd4b242dead1313f5749887a96485bd512429eae9310f24490a793e404fd0c242be46d211f53090afaba4c43c300003f7eeddbf000019117802884140284100000c804a00a47aa1f400006243ea59216f150908f8a84847d5b2629e6d9314f0000000028010000019007fdffbe3666c0000c487d4b242dea79210f25698b79344047c95a62de279310f0000800000000000019003f9b7b777bec0000c487cd15d2621ea79210f14490a7a9e4843d50a02dea79210f085bd5b2629e0000400000000000032002897f7aefb580001890fa934043c215f56e808786003f7f3dddfaf00003226f0857c512429e10af800000001002000000c8007effdb3367200006243ea49313f14490a78029ea59216f56c8087a000000000200000000c8003e6fdfa3fb600006243e10b7ab48001eff9fbbfd600006243ea65013f326c98a7ab64c53c4f2421e00000680001000000320003bcb7eea7980001890fa96485bcc8aa029e4d9314f00010140000800000190000575af77bec0000c487d0010f004fc522621e279310f000000100000000001900005fb3e77fe40000c487d54a023e870c4400005fefdcbb000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,53),(2,35)] 0 31 44 0x37c88a799e4843c912429e461215f52c90b799e4843d4b242de6d9314f4fdffbfe38eefd00001888fa9e4843ccf2421e461215f52c90b7a96485bd0db2629ffbbf7fefdd7b900003111f3334490a799e4843c27666023f0836fcb7edbb6de00006243e89fb7f1fe7ddffa00003111f484908f99a1e4843ccf2421e659216f34490a79984857c912429e679210f32c90b79984857d3e5b89f57abff600006223e66889214f34490a79984857ccc242be479210f34490a79984857c215f34490a7a1944453d0522427edbbf7bcdd9f8100003111f343c90879996485bd4b242de66659216f32688a7bcff9dfbb73fec0000c447cccccf2421e659216f333c9087996485bccb242de659216f4447cdfbfb7a6bb880001888fa46484fccb242de659216f24490a79224853d4f2421e461215f53c9087993484fd4ea22dffbfb5f2f1ddfb00003111f09f5febfff8b0000000604de6479210f23090af98229e6c1311f0453c4f2421e8fbbf7feecdfc100003111f353c90879984857c8f2421ea79210f36c98a7a1eff9ff3f57bec0000c447cd4b2021e666d9314f1dffbfb7ecffd80001888fa1e4843cd4b242dea59216f33090af9984857d5d2621e81b7f7feedc3fb00003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,53),(2,35)] 0 44 55 0x1a24853cd4b242de489214f0853c3484e223f414490a7a7efb9fbbf36de80000c447cd4b242dea79210f52c90b7a9e4843d4b242dea49313f426c98a7feffcffbe36e6c0000c447cccd4b242dea59216f53c908786eccc047ea59216f0c3dfebfdf3bffe0000604de279310f3dff26f6eeffd80001888f9999e4843d4b242dea79210f53c908791e4843c37fffb7ff8fffe80001911fa9e4843d15b2629ffbd12fef5dfeb00003111f3330b7ffaefdfbeffe00006043e461215f52c90b7a96485bc30fffbb9eeeff7800019137a96485bd0512429e289214fdcffbbf6ccdbc80001888f9a96485bccc242be6489214f52c90b7a27effd8f9f77dec0000c447cc912429e461215f23090afa27effdf73f77fac0000c447ca0a229e6a59216f52c90b79184857ccf2421e6689214f150908faba4c43d4da229ffaff786fdd4fb00003111f0453ccd4b242dea59216f52c90b783efef7d7ddfbfb00003024f334490a7a96485bd4f2421e7f8f95d6bddefb00003111f33334490a79224853c2824e020f52c90b799e4843c4f2621ef9ff7e8f9dffb00003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,53),(2,35)] 0 55 71 0x316880b79beffdf7bf000000000c447cce02a8447ccc9ea029ebbff7fefd800000003111f324490a7c055088f9a224853d142423febff7fefdc00000003111f343c9087a1e4843c912429e879210f3f9eeaff7ee80000001888f9224853d20a021ea79210f3fddfbff7ecc0000001888f99a1e4843cff3feffd7bb80000006223e6a79210f3448909f9feafdffbf378000000c447d112429e67fb7f7fefddf0000003111f30b767ab7ddbee0000006043e7fbbf7fefddf8000003111f0bf3beffdfa70000000604de905010f23090af9fef7dffbb77f000000c447ccc58202de6a79210f53c9087aa4484fff3deff5bbbdc000006223e6489214f33fdfbbfb7eeff800001888fa1e4843cd4b242dea59216f14490a79184857c4c242beae9310ffdbdbff76e1fc00001888f9a1e4843d4b242dea59216f0feffabfbf9ffd00000644de489214f23c908799aa4484fd15a2627e9fbd85dafdccf800003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,53),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,53),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed53 : checkOwnerSeed 36 53 = true :=
  Free.cover_seed r36 (by decide) top53

set_option maxHeartbeats 0 in
abbrev top54 : Free.Cover 36 (Cert.seedSt 36 54) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,54),(2,35)] 0 0 31 0x54a423e10a79a194857d4fa421e10a78429e10a7a9f4843d04fa421e810a780dfbdf716bf800000c447c102fd7bf7eb80000001811f8a64043c85d222de22e9116f0443c8fa02be18afab44c53c498222be2226c5015f0c57c315f005bd0300007fe7ef3fe000018917804008004080900000c8082513d4304a00000604fe10a78629eae9310f40c53c000000200000000006403feffcf5bbf400003121f0853d4ca42be1b35d01278429e6001000800000000003200f77fa7edcfb00001890f98429ea5d216f0c53c314f0c53c000040400801000006400dc4f5fcbef600003121f30857c215f22e90b78629e18a7800000000000080000c800fdffb8b7ee800006243e10a789a404fd5ba021e22b0fc621e0000004040120000032001f7bcfcdf4b00001890f8629e10a78429e2210a7842de60000000080000000032000f77e52dbeb00001890f89f4843d5a2627e18a78629e18a78003b777f6ff980000c447c8c2029e64c5014f0c53c000500802000000006400047f9fcadf600003121f0c53c214f0c53cc00000000041600000640002ffdbd9f4200003121f0853d0010f0c53c000000500a4100000640000fad7d89f400003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,54),(2,35)] 0 31 42 0x66665215f0853ccba42de65d216f0f79fdfeeeb3fbc0000644de10a791f4843ccfa421e86d1313f085bd2efc9be8fb79ac00006223e610a79994857c3ffb77fedef6ef0000191378429e18f77bffee67ff80000c483c210f0c53cda2627e81a529111ffdf7bf76d67d180000c447cccba42de10a78429e65d216f32e90b78694a4447e65d216f33e9087a7dfcbf9726ffd80000c447ccc214f33e90878429e618a79b04c47c314fcbff7fee6dfb300001888f999997485bcca2427e2b1016f0853c31bff76ffa5fee000019137a271fb9ff7d2f7d80000c447c214f30853ccfa421e1284014202210100000c4bcf45e7a2f3d000006067e10a79a994857cd5a2627e6d1313ff8fb2febcdfdb00001888f999997485bc3786a023f23290af8429e10a7a219cffbfe6d2fd580000c447ccc214f33290af997485bc210f0c53c214f56888a7a15ffbdf7f45d980000c447c214f0853c214f0853d4b2021e47d210f0853ccba42de18a7a0dff9b95f4ffd00000c447cccccba42de10878421e187dfbf3ef57bf00000c88bc210f0843c214f0843d5d2621e805f0fe5fc9df600003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,54),(2,35)] 0 42 55 0xcc214f23e9087914484fc8ca42be818a7ddff9ff3d6ffd00000c447cc214f0853c214f53290af843dfebf7ddbffe00003026f0853cfefdd7e9fb77ec00006223e87d210f43e908798429ea5d216f13e90878429ea5d216f52e90b7843dcedfb9dbf7200003024f4faee27afe5ffb00001888f998429e17e77bbbfd5e0000000c487cd4ca42be45d216f22e90b78429e18a78629eb3feefdc5bff400003111f0853c214f0853ccca42be810a7a08ac3f1887fdffbdf776fc580000c447cc214f52e90b78429e10a78429e47d210f228909f8429ea5d216f3fbef75e52dbfb00001888f999999f4843c36652026f0853c314fe37f6eefedffb00001888f99a25484fcc214f0853c4fa421e10a799f4843ccfa421e65d216f30d294888fc114f13e9087e56d1fa7f2b7d80000c447ccccfa421e0efbf9dd7f3bef80000c093c214f087d5deaff17fa800006243e1087a2218629eb7feff5bd9f4200003111f33330853c214f07fdddff3bbff7400006049e45d216f33e9087a39beb7e7b6ffd80000c447cc214f30c53feffddfbfb7fec00006223e10a798429e665215f332e90b78429e10a78629e8f7fecfc7dadf600003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,54),(2,35)] 0 55 71 0xc214f82ae111f08993064c98000000006045e6677feffdfd000000003111f3382ae111f0853cccdaffdffbfb000000006223e617bfbbfcbf780000000c09bcc214ff3ff7fafed00000001888f87f76effdfde00000003226f0853d5a08447cd0fa421e668a5211ff9df7fefecc0000001888f8429e4f9014f3faff7fefede0000001888f9a1f4843d1e2027e7f6fe7fdfdbe0000003111f0853c214f43e9087a2548fefc7ffe3fe0000006047e10a799fd5d97f7f6fc000000c447ccd0fa421e10a78429e865215f13e90878429f779ef7dfd378000003111f344a909f99edf7bff7f6ff000000c447cccc214f53290afa97485bc210f0c53c214f6bf77befecbb000001888f8429e10a78429e10a7925484fc8ca42be10a7a97485bc8ca42bff7f66e57d3ff000003111f33352e90b78429e495213f52e90b789f4843c214f13e9087aba4c43d3cbe1fcbf97be000006223e6691114f0853cd4ca42bea65215f0853c214f0853d4ca42be18a7a0429f737cf7dc5bfe000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,54),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,54),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed54 : checkOwnerSeed 36 54 = true :=
  Free.cover_seed r36 (by decide) top54

set_option maxHeartbeats 0 in
abbrev top55 : Free.Cover 36 (Cert.seedSt 36 55) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,55),(2,35)] 0 0 32 0x22a4847cc922429ea59010f2409087a3f4043cd5b2629eac1311f03fef79deaef600001888f99a9a4857d4c242dea61216f53090b7a98485bd4c242dea69215f53090b7940404fc922429e1837f7deff7bdf00000c093c8d242be00b79244853c8c242de183d767faf4bf500000c093c522429e183f637fb133d800000c88fd20262bead1313f56c98a7ab44c4fc1390291aa07d000006223e2a9211f005bc552423e1087a98485bc552423eae9310f568989fa2060004bee5d72f000003221f03faffdfe924200001888f8629e00b7aba4c43d502421e10afa008000000000000000c803f9ff7fab5d800006243e2d1313f26c98a793d404fd5a2627eae9310f3000004180220000001900777da3f4c7b00000c487c215f0857c215f110c01facfd63e93800006443e10af842de291214f0000002004008000019002f3becf5f0900000c487d0d242bea79013f568989f802dead1313f568989f801d7f6ff5f9b00000c447c8ca029e491214f30000000000004000019000f7feff5fe900000c487c9b2629e8281210f0053c016f0c0019dfffbdf180000644dead1313f00001000000000000190007772fe5ff200000c487cc8ba029e4e1013f356c98a7800058000000000000c800193f5baffd000006243e299213f23480a79364c53c9b2629e8ad9314f000020060000000001900016eccf5fe900000c487cc316f11568989f8a04843c00000012030100000640001ffb4c47e000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,55),(2,35)] 0 32 44 0x34890a79a04843c922429e491214f34890a78aa4847d5a2627fefedfd9fd77ec00003111f333333090b7998485bccc242de681210f34090879a04843ccc242de98df1fdaf57bec00003111f33333090b7a9a4857c27482021f09e9b808fc214f33090b79a04843ccc242de691214f4477def71bc36b600001888f9a44853cccccc242de681210f336c98a79b64c53fd8ebff77aff9800006223e66681210f30853ccd82623eeffdff3d97fec00003111f33332a909f84ffb5fdbecdff400003021f24890a78671f5ffdec3ebc00003226f44d6fedfde6bf7600001888fa204843cc532427e681210f33090b7998485bccc242de6669215f33090b78421e6e1114f4f4fe8f4fa9bf600001888f998429e6a61216f240908791a4857c214f1409087a06007dfbf78fd7800003222f0453ccffbdf672f6d800006223e66869215f4409087998485bd502421e6d5114f568989f9bcf7feff1fbb00000c447c3377efdfbe30000000191178a04843d4c242de281210f24890a7a9a4857c922429ea61216f14890a7aba4c43d0dff3bf3f227d800006223e66610878421e1087a98485bc210f0843c210f53090b78698ac447e882d48ffbdd17e800003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,55),(2,35)] 0 44 54 0x3344090879a98485bce1202de19f7f4befe57df00000c093c522429e10afa6a7f1feff57bb00000c447ccd0a229e491214f53090b784f4dc047ea61216f23490afa98485bc210f154908fa1fbf76da3f4cfb00000c447ccd22429e691214f0d315888fc502421e491214f23090b79244853c34c56223f0c03fb3fd7bfb680000644de8ad9314f085bd0522429f6fbccfb3d7c2400003111f334890a799a4857d4c242de491214f34090879a04843cd22429e2b9316fd7beb79feaff600001888f999c44453c922429e469215f3437fefbdfebff200001888f9a44853cd22429e491214f33090b79244853c214f340908786000cb972c5ca800003122f568989ffbff762fe5ffa00000c447cccccc242dea61216f34890a799a4857cc8c242de881210f31409087ab64c53f97d93b5baffd000006223e66a69215f53490afa98485bc922429e44fccc029e461216f3409087847ffdf667d7ffc00003126f456c98a7bbef6e8cf5feb00000c447ccc2806a124f53280879244853cd02421e691214f14090878a44853d5a2627e9edfde93bd7fc800003111f344c909f99a04843c8aa427e681210f34890a78229e9e7bdffbc97f6c00003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,55),(2,35)] 0 54 71 0xc922429e1bfdf3bfdf000000000c89bddffbff6f8000000006223e6899213f3b3feffdfe800000001888f99a26484ff5ffbff7fa000000006223e6491214f4409087a204843f9ffbff7ea800000006223e501014f27e80a7a244853fdffbfe7fac00000006223e66491214ff3feffdfeb80000001888f9926484fccfd7fbfe7faf00000006223e66491214f4409087fb7f7fef75f0000000c447d102421e299213f24890a7998421fecfd7fbfd3e0000003111f344c909f91b404fc902421e881210f4b7beffdbebd8000001888f9a04843d132427e491214f53480879845d84eec35760000003023f1409087fbe73deff5fc000000c447ccd0d242be881210f23090b7aa04843d5a2627f6f1dffbfd7ec000003111f24e88a78a04843d4c242de469215f24890a7a9a4857cc922429ea61216f14890a78621fefe9df9f913e000003111f33331409087a98485bd4c242dea61216f24090878a04843c532427ea61216f14c909fa6b503fef755f800000c447ccd2a229e6491214f24890a79204843c8c242de6ad9314f560988fd9fe7bcef5f7a00000c447cc922429e469215f23490af8421ea61216f54090878629ead1313f440c00097dcbae5e000006443feff4ffbfd2c8400003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,55),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,55),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed55 : checkOwnerSeed 36 55 = true :=
  Free.cover_seed r36 (by decide) top55

set_option maxHeartbeats 0 in
abbrev top56 : Free.Cover 36 (Cert.seedSt 36 56) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,56),(2,35)] 0 0 33 0x689d213f347e80879a1b34453c3bf7fef797bb000006223e285210f3344e909f9841fd9e7fb9cfc000003024f14e909fa9b4857c50a421ea65216f54290879974043c30f7c6f3faef8c000019137919485bd202021e8fd010f24290878616f83fff4df8000003126f14a90a7aa14843d5d2621e880442ce62c5a5800003111f156908f8b44c1ff76ffbbdfd000006447e501315f48098af842be880f7bf77fcedc800003111f54290878a54853c53a427ea6d215f542908799254853c8ca42dea65216f5749887842de60699bf3ecf35800003111f5429087aba4c43c92a429e000002801002000003201fd3ebf67dec00001890f99354053cc000000080201000006401fbff7bcedd000003121f0d396888fc92a429e495214f1429087a99485bc01000020000000000640073df6fcfed800003121f085bd5a2627e10b7842deacd013f0843c216f1429087842de0000080000000000032003dfbb6a37a400001890fa2a14843c8e2029e8a59010f56a809fab3404fd5d2621e00337c7f8ff9800003111f14a90a7ab44c4fc8da029ea6d013f568989f800000200400000000c80031fc7f9ffa000006243e10afa99485bcd958800177efe8fb8000006243e4d9314f53290b79184053c00000100200400000640003fb1fcffd000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,56),(2,35)] 0 33 45 0x666666d215f33690af9a14843cd2a429e665216f305f188093cccca42de6d9314f1429087b1b8ebc7f3db600000c447ccd2a429e695214f33290b7836bfbed5fddaf800003024f09f188493cd2a429e6d9314f33088a7f7fafb57f3cf600000c447ccccda42be665216f34a90a799b4857c210f4edfdff97c3fec00001888f9999485bccca42dea65010f3429087999485bccca42de685210f34290878ab4847ccb2229fdfabfb51cefd800003111f44e909f99254853cd0a421e495214f0853cd0a421e10afa0229fddfbf7734fdd000003111f084fcccc36c96223f084fccb2427e659213f09d208087c90a421e659213f57488a7a265ca5fcf73ed600000c447d10a421e665216f33290b7999485bccca42de665216f24a90a7ab44c4fd50a421e5dfb96f7ecfed000003111f31429087a994043ccca42de285210f0453fbff7e6fe9ffb000006223e666d215f53290b785f6ebb77d9bed800003021f1329bfdcfbffe3b9e00000c89bcdba229fdff9df7f8ffd800003111f33333290b78a14843ccca42de665216f33290b79214843c92a429e6d9314f14290879b54453c9f95f8bf9edb000006223e89d213f33690af8421e495214f0843c8f2023e10878421e665216f085bd5a2627e5eebbf5ec775800003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,56),(2,35)] 0 45 55 0x334e909fa1b4857c92a429e66d215f53690af8a14843cc92a429e465216f53290b78629e10b79b7a62fcfb3ed600000c447cd2a429e666495214f53290b784f8e4047e465216f0defd6ffdf9fbf00000604de90ffa7d7ecffd800003111f332429087a99485bd4ca42de69dffbbf7bcefd000003111f33354e909fa9a4043c50a421e495214f3429087842be285210f37498878a54853dbbb7aeef9fa3000006223e715114f324a90a79254853c92a429e459213f3429087869cb4447e10878a54853d5d2621eac1311fe7fdf3b6a37e400001888f984dd4c24de669d213f333290b79a14843ccda42be495214f34290879a54853cd0a421eae9310f8f39ba3fc7fec00001888f8229e6695214f34a90a79a14843cd0a421e495214f34568989ff7be3e8ff3ff400000c447cd0a421e685210f24a90a79a14843ccda42be1087842be8a71114feffddebfa3ee800001888fa27484fcccca42de665216f43690af9a54853d4ca42de8ae9310fcfddf73fc7fcc00001888f987dffaff7d5c00000003223f23690af9a9a4453d5b2629edffbff7f4ffc800003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,56),(2,35)] 0 55 71 0x448aae211f386b6111f330847cebff7febf8000000006223e66885210fcffdffbfe400000001888f998421fdffbff7fc400000003111f442908799f3feffdff380000000c447d13a427e501014f24a90a79f5feffddf3c0000000c447d13a427e61feeebfff57e0000000c88fd13a427e911010f44290879e6eaffcff3e0000000c447d10a421e689d213feefdffbfe7e0000001888f9927484fcc50a421fdefbf77fcfe0000003111f324a90a79214843d12a429e495214fefbdffbb67f8000001888f9999254853c17c7e026f1429087842be29d213fecddefbfe7e8000001888f9998a14843d4ca42de49d213f23290b7a444043c92a429e29d213f14e909f8a14843e9f95f8bf9ed8000006223e695214f43690af9254853c92a429e909010f24a90a7a9b4857d4ca42de10b7ab44c4ffbdd77ebd9ee8000006223e6689d213f324a90a79a99485bd050a421f5df3ff7bcbdd000003111f334290879ac5691dffe6dff77ffa00000c88fc3fffcffbe6fff000001911f86fff95fff0bff800003024f0857d5a2627e9df79f77fcfdc800003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,56),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,56),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed56 : checkOwnerSeed 36 56 = true :=
  Free.cover_seed r36 (by decide) top56

set_option maxHeartbeats 0 in
abbrev top57 : Free.Cover 36 (Cert.seedSt 36 57) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,57),(2,35)] 0 0 34 0x6666669216f33490b799c4857d4d242de1bf3b011f9089ff9dfff71ffc00000c053d04b87bdfbaff6000006223e8a1213f3150909f91c4857c932429e2a9016f23890af91c4857c8d242de469216f09bb4808fc532429e10878a64853c376a6026f0d417888fd5d2621e82e9310f360988f85bdebb0a268000000c447cd4d242dea69216f53890af8ac4847c532429e299214f144908783fde5bff53ec00000c447c532429e871215f005bc912421e299214f0857c532429e8ad1313f0c006eff773db2000006447ead1313f05fbde7fcf40800001888fa404c57cd5b2629e07f7f6ffdf7b000003111f35749887ab44c4fc215f0857c9b2629ea89016f085bc5d2621e008000020000000003200897f7aefd5800001890f993d404fc9b2629e4d1313f14c90a7ab44c4fd0000000002000000006401f7feb3cbda000003121f085bc216f427480a7842de80040080800000000032005af97aeef5800001890faa1404fc316f0053c9b2629ead1313f0000000000400000019001dfbbfb6dcc00000c487d4ea027eb92001bfe7feff5800001890f8a64853c512421e275013f150909f800081002000000000c80009f5febff2000006243e46d014f534809f9374053c9b2629eab9013f56c98a7ab44c4fc00000800002000000640007fadf9e68000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,57),(2,35)] 0 34 47 0x6699214f34c90a79a24843c8d242de1000dfd9be7fec00000c49bf7fcdbdbfbff6000006223e66699214f24c90a783f777be6fd7dd000003024f23490b799a4453f3fefd8f7bff6000006223e66699214f33490b799a24843ccd242de699214f5749887a1b64c53f37efed7daee2000006223e6689210f33490b799a485bc27c62124f34c90a79a24843cc3505e223f158908f9a64853c114fded2ed6fe67d800001888f99a24843d4ca021e499214f33890af99a485bcf77eff4dfbef6000006223e66669216f34490878ac405bcdb2629e6d9314fdbf8ff7beffd000001888f87bee7dffbd800000003226f32449087997484fd4e242be86ed114f37688a79b44c4ff77effdd7bf82000006223e6669216f22e909f99a485bcdd2229e8ae9310f53890afeffdffbe36e6c00000c447d112421e66669216f0853ccd242de11f7cf61f36fdc00000c49bcce242be610a78429e689210f4c7caeb5e6f7d800001888fa224843cd4d242de669216f353490b7a4ff9dfbfd3fec00000c447d112421e6499214f482808791a485bc8e242be471215f14c90a79b74453f6feffddb07f6000006223e10878421e499214f0843ccd242de68bbf7feffc7b9000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,57),(2,35)] 0 47 59 0x1999a9a485bc932429ea69216f0df9d808fc445402000100008000000677ee7bf79dfbc000003223f23890afa6970f7bf75fe800000c447cd2a229e6a69216f53490b7a9c4857c8e242be299214f158908f8a64853c512421faff396ffd4fb000003111f34888a79a64853d0e242be471215f24490878a24843c215f414490878a24843d0542427fbbf5bcff9f81000003111f324c90a798629fbff6f6ffdffb000003111f333449087a9a485bcd32429ea89210f14490878a24843c3505e223f23490b7842de6e9310fde893f7aeff5800001888f99a14453cd4d242de2b1016f53890af98bf5f00b78a64853d0d116feb7dff9760000006223e699214f34c90a799a485bc932429ea65010f24c90a79264853c512421e2b1211f4dfdae97aeefd800001888f9a64853cc932429e10a799f4453ccfa229e289210fdf7bf77f6dbd800001888f99264853c8e242be8679114fdffbfa7feff5800001888f9a64853cccd32429e689210f53490b79264853cd12421e689210f53490b7a9d4453e5b89f5febff6000006223e699214f30453ccd12421e17b6cdb7ed3f6c00000c487cd32429e499214f324c90a799c4453cce2229f8bb2ecefdfdb000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,57),(2,35)] 0 59 71 0x3388ba111f3450909f9a28484fe77effdfda000000006223e889210f09629809bc932429e68b1211fdefaef7fe400000001888f99264853ca0a029f9fb7feffdc00000003111f34449087a454043f5febfdffbc00000006223e165ed7ffec600000000c09bce22e8447cce22e8447d112421e8893cc78299ae040000001910791c4857cc912421e8a1213f5449087ef7df5af77b0000000c447d112421e899214f44490879224843e7ceffdffbfc0000006223e699214f348a80878029e469216f23890af91c4857c532429fb777feedc3f0000003111f3309bb66eddbb760000006045e471215f084fd4d242dea69216f33890afe7edffb6e6de000000c447cd12421e689210f24c90a7a9a485bd542427e7bbd7feffd7b8000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,57),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,57),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed57 : checkOwnerSeed 36 57 = true :=
  Free.cover_seed r36 (by decide) top57

set_option maxHeartbeats 0 in
abbrev top58 : Free.Cover 36 (Cert.seedSt 36 58) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,58),(2,35)] 0 0 36 0x62a5213f333690b78421e675215f0843c210f0843c210f36a88a79e737c7fa3fd800000c447cc210f0843c205c682e74173000001811f8421e187cb9f3e74f9800000c08bc210f0843c8c2427ea6d216f0d6a08887c53267feadbfc97d4000003226f0843d4da42dea6d216f44316ca6314f43377e6b281b0000001888f8ad4847d4da42de29d214f15a908fa984043c53a429e810878b34453c7dcb7bff3768000006223e1087ab8404fc210f30c43d03fdffbfa3be4000006223e610878a74853c210f30c43c1fdffbdf35e8000006223e10af8421e901315f0857c014f28098af9404c57c210f0857c210f40395f8bfce9b000001888f8629e1887b643100bbaf5ee5ed800000c487c216f085bc210f0843c310f30843c53a429e01e3f8ff9fd4000003111f0c01dfbf7ebdd8000006445e471014f26e80a7842bead9314f0843c000000010000000006400efddff1f62000003121f0843c210f0843c0000200400000000064006fcdfd9ff6000003121f0843c310f3240908f98421e10878421e000100000000000003200075ebfced9000001890fab44c4fc310f0c43c210f0c43c0000404001400000064000f5ddf9f44000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,58),(2,35)] 0 36 47 0x45a908f98421e10879274853c210f0853c210f0857c56a621e66d114fbbf7ee66cfba000001888f8421e10879274853c210f340908f842be61087dffbbf5f67dd000000c447c210f0843cd3a429e108799d4857c210f30843ccda42de66d216f0843c216f3bd337e5dcf6b000001888f98421e66d216f07d6dffa9fbf58000006049e69d214f077b9bef373dec000006049ea61114fbff3beef4ffb000001888f99a74853c210f5348087836fefedefddbe000003024f09e978493ccda42de1087a5febed7be73d800000c447c210f3330909f998484fc93a429e1087998484fc210f429ff7eedacdf9000001888f9a29484fcc210f0843cccda42de10af8621f77effdeb0f76000003111f0853cccc35a82221f152909f8421ea75215f0b7f5bfbdb9efc000006043e10878421e08a78229e65ca5fcfd9ed6000003111f30843c210f0843c93a429e10879274853c93a429e108799b485bcef7dddaed0fec000006223e666108799b485bd4d2021e1ff73ef7fd6e7800000c89bc8da42de1bffaf8ef47f5800000c89bd07fd3ebf63fec000006223e66649d214f15480b786ffebfbfd1fd6000003226f0857c310f568989f98bb5918878621f67ef7dff1f42000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,58),(2,35)] 0 47 60 0x1ad4847cd14a427e61087a9d4857c210f0843c210f0843c456248c43cf39be3fd3fe8000006223e1087a9b485bd4da42de49d214f24e90a79274853d0210f56c98a7dfb96f7fe7ed000000c447cd2a229e1087a9d4857c210f30c43d2ffd7fbfa3fe4000006223e661087a9b485bc210f44bff6fef7cdfa000001888f998229e1087a9b485bc210f0843c210f240908f8421e875215f0843d27e55e2ff3b6c000006223e66108787fdcf3dffdb9e000003226f0843c210f53690b787fbe77fff97ce000003226f33a90afa1bfbdf3ce5fd800000c447c2b7e7dfbf6800000001891799a74853d4da42de10878421e69d214f30843c53a429f7be3b8ff9ff4000003111f30843d4da02de69d214f0ffedfbf6f3fb4000006447e10af9b64c53c210fbef7eeff8fb9000001888f98421e10878429e108799f4453effdf9bfb3fec000006223e66610878421e10878421e66d216f3240908f98421e10878421f1b8eb57f9db6000003111f0843c210f30843d4da42de2bd016f0843c3fdb7fdfb4ffb00000189079cd7bfe6de7fd800000c447cd3a429e675215f0843c93a429e481211f0843c210f33690b7a0621f7baefd7b9dd6000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,58),(2,35)] 0 60 71 0x421e49d214f33ff7feffc000000001888fa2d4847c210f30843cefdddf9ff2000000006223e89d214f24e90a799cffaff7fe600000000c447ccc210faff7feffce00000001888f8421e49d214f324e90a7a29484fedfdfbb7f3c00000006223e6610878421e777effdef1f00000003111f45a908f9986b504443e8a5213f43a90af91e404fc210f32d56fe7fcfc0000001888f98421e108799204047cefb5fdaff3f80000006223e6661087a9b485bc4496a08847c8da42de22ddb4629e3ee9f5fb9fe0000003111f33324e90a78aa405bc37fb5fdfeafe800000191378421e10af8621ead1313fb3b7beff8fa0000001888f9991d4857c210f24e90a7a9d4857c53a429f6faffcfe9ff0000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,58),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,58),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed58 : checkOwnerSeed 36 58 = true :=
  Free.cover_seed r36 (by decide) top58

set_option maxHeartbeats 0 in
abbrev top59 : Free.Cover 36 (Cert.seedSt 36 59) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,59),(2,35)] 0 0 33 0x15090a7a9c485bc013f284809f93d4047c5a202de4f1014f087fadbff697f8000006047e2a1214f0c0397dcbea570000006443e291210f57498878ff3acedd663000000c447cc552427ea79215f15090a78a2e43108f8a84853c542429ea6d010f27a808f99c485bc8ca027e4e5014f33c90af8a84853c522421ead1313f054b35b72cb6000001888f8aa484fc542429e10af842be10af842be291210f26c98a78a44843c215f168989f8a84853c1b9af5faad90000006223e481013f23e809f8429e10177dbfed7d6000000c087c210f0857c30065f72fa934000001910fa01f7fcfec79a000000c447c216f085bd5d2621e475014f085bd055b2027e10b7842de1aa33111f800000000100000000c802bfb1de8758000006243e2a1214f13c90afab44c4fd5a2627e291210f0043d502027e24f5014f56e809f800001102004000000c80127465cbf98000006243ead1313f0c53c9ea023e00b79344047c9ca029e4e1014f085bc0028810001000000064008abb3c5f2c000003121f23890b79344c4fd7298800b3f1ee9fc8000006243ead1313f574988791c4053c90a023e00a78aba4c43c0005088104200000064000c789759e8000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,59),(2,35)] 0 33 40 0x45c908f8a84853ca2a027e4a1214f23c90afa434043c214f0d519888fcce242de6e9114f154909f9ba4c43df7bf3770bfc0000006223e2a9213f345090a799c485bcce242de679215f33890b79284853c90a423e671216f0b7fbebfd4bff800000604de691210f0857ccf242be6e5114f37288a7b3735ebf15b2000000c447c34a0f5994000000000191078b24a77afcefca000000006049e662a9213f33c90afa9c485bc35c86221f33890b79284853d4da021e4f5011f488808791c485bd4e242de2a1214f15090a78c04c57c3000eb3282d6600000189078aa59adb965b000000c447ccc210f53890b78421e4f9011f27a808f86a8cc447e1ae43110f87ffdbfebf1fb4000003226f0843d5d2621e1087a2ff3acedc763000000c447c5ca221e2d9315f1728887862de08b79b54457c60262de261016f24280979364c57c17ecfffdbe7fa000001812f886fe9ff5fd8ffc000003122f172888788ab64c57cdaa22be8008040400100000003250aa9f48a154000001813f99a9c485bd4e242de19ff7f2dff5ef000000c89bc33dcfbfffab9e0000019137862de18037dbbed5f2000000c487cd82623e57d7dbff57c4000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,59),(2,35)] 0 40 47 0x847cccd0a423e0ba4f01279a14847c9ea023e671216f342908f9a14847c1fdc9ff3b2ff6000001812799e4857d0db2629e83ede7a375b8c000003111f35090a7a244843ce02229e671216f0d519888fcce242de15cb172c5c397000000c08bcd22421e465213f0853c2dfef7dbfaefa000001890799c485bcce242de88ddddc96b47e4000003111f37e88a79999c485bc276abb7ddaee8000001890f99e4857cce242de671216f07bdbff73fbef0000006049e4a1214f0df9d808fccf242be174e1d3a5469d000000c48bc27e66124f54890879994453c7ca7e12ebf58000006223e8b9211f44890879a84853ccf242be0dbb76ed5b376000000c08bc942429e671216f33890b799c485bd4f242be8dfd9f8d74fec000003111f335090a79bd4453ccf242be665213f33890b79214053c9ea229e911010f27a88a79bd4453cdea229e6f5114f35090a7842de6f5114f7dc55d962f96000001888f8aa484fd142429e62a9213f53c90af9a84853d4f242be671216f5368087a9a4043c9ea023e26a8cc427e671216f232809f99c485bc4f242be1a13f09379ba4e8c997fb000000c447ccce242de2a9213f0fe3bf1ff0bfc0000006043e1fdf3b2def3e7000000c89bc214f23890b7a9e4857c1ffe5bffca7fe000001812799c485bc114f0453cdb2629efd5fd8eb43ec000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,59),(2,35)] 0 47 54 0x199c485bcd22421e1e7f7d7fbc7ef000000c89bc55202de4a1214f23890b7919404fc3dfadbf7baf7a0000018137a9c485bc572423e2a1214f0d519888fdfabeb1de87d8000006223e4462a9213f24288a78a84853ccf242bea6d010f24288a793d4047ce22021e671216f232809f9214453c90a229e86e93a32e5fec000003111f335090a79a84853d4f242be6a1214f33890b79284853c9ea023e4a1214f23890b7a9e4857cd22421e1fee7d7ffd5cf000000c89bd20262be10b7aba4c43df7153678be58000006223e715114f35090a79a44843cd22421e0f7f3eaff75df000000c093c942429e471216f23890b79a84853ccf242be8dfd9e8f74fec000003111f30bfbbbafffb700000006241ea79215f35090a79a44843cd42429ea79215f0bffbfe7c7bff800000624de911010f35090a79a84853c2ff0ff8ff87fe000001890fa9e4857cce242de671216f447ec8b9ba8d96000001888f9a84853c114f33890b79a84853c2ffeb8dbfeff600000189379284853ccf242be465013f0853c2dbaeddf6afb6000001890f9a84853c572423e675114f33a88a7b777727ad1f9000000c447d172423e66671216f0d519888fc2cf8f3e7ce9f2000001811793d4047d222021e4a1214f35090a785f39f9dfc4fe4000003121f33c90afa19c4453d5a2627e3ede79375b8c000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,59),(2,35)] 0 54 61 0xccc4e242dea71216f27a907003841c20e000000c487c2dbc7ffffa7ec00000181378a84853d4f242be67d3004edfeaeed400000191378aa484fdaf2fb7feaf80000006223e666a71216f53890b787ffcfcb7fdfbc000003226f0ff71efffeae7800000644de2a1214f568989f8600064c991264000003022f0c43daf8fb7feaf88000006223e662a1214f53890b7945404fc942429e4f5011f16880b7853244c993064c000003022f0a7bae6fbcb7d800000624de2a1214f0c0387dcbea570000006443e291210f5749887aff1acedd763000000c447cd2a229e1376b0907999a44843ccf242bea71216f0fffa7fd7fbf6800000644dea71216f25090a7a9b4043c9ea023e271216f232809fa9c485bc4f242be2a1214f15090a78a44843d5a2627e2a926b6e596c000003111f34888a799a84853cce242dea71216f53890b79284853c90a423ea71216f0fffb3fd7ebf6800000644de291210f0857d5a2627ea2d924629e8cdcd7afd56c8000003111f0453c114f28a809f99e4857c8e242dea71216f33c90afa9c485bc215f33c90af8a94c01bdfb4fbbd0000006241e8efdebafb1e68000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,59),(2,35)] 0 61 71 0x891210f154909f9284853c552427edfdfdbff4000000003111f308a912a54a8000000006045e2505013f15090a7852fd3f5fe5000000003024f3eeefdfea800000001888fa2e4847d122421e4f5011f34feffdffac00000001888f988a84853dbfbff7feb800000006223e2a9213f45090a79284853c45152427e66fd7f37f5e00000003111f30e225809bc2ebefddffeb800000018127a1e4857c388e2026f7befedf7af80000001888f8aa484fc3f5efdfbf6e0000000191179284853ca2a027e4a9213f53c90af842be2a9213f75ef5dffaf00000001888f8aa484fcd142429e4a1214f240808791e4043c942429e475013f154909f84999fffe51340000003126f1489087842becdcd7afd56c0000003111f09fdb5fefa8000000006247e11db5edef6400000000c487ccc552427ea71216f0bf9afff7dbfc0000006049e495013f25090a7a9b4043c48e2027e471216f53890b7a9e4857c542429e2a1214f18098af8aa59adb9658000000c447ccc552427e495013f154909fa9a4043c4552427e1ae43110f87ff5bfebf5fb0000003226f15090a7aba4c43c522421e8bf4eb3b75d80000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,59),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,59),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed59 : checkOwnerSeed 36 59 = true :=
  Free.cover_seed r36 (by decide) top59

set_option maxHeartbeats 0 in
abbrev top60 : Free.Cover 36 (Cert.seedSt 36 60) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,60),(2,35)] 0 0 38 0x210f30843cd3ff77efecbfb0000006223e6895210f14a9087855f1faff29ef8000003126f15290a799224847cc52a421ead1313f3ecbfaff4f6c000001888f98af4847c92a421eaa1016f15e908f9b64c53d7f6eeffd9fb0000006223e2a5214f13e90af8467aff7ffc7d8000003026f276808f91a404fc32ddffbff4bbc00000191378421e2a5214f16c98a78b44c4fd0ef7eedbcaa30000006223e2a5214f284809f8a54843c210f15290a7a22b35109fab44c4fc7f7beffcb330000006223e62a5214f14a90878ac4c3b6fff5fb2f000000644de10af9294853c8ea42de4e5013f26e809f985c4f5feb776000000c447c54a429e009f8a54843c014f27280a79294853c57a423eae9310f0c007acca0b590000006441ead1313f07d7cbff2748000001888f842de295210f18098af842de301315f085bd0073feff5aeb0000006223e2d1313f26c98a789344c4fc4014f26c98a7aba4c43d5a2627e2a5214f01defb8b6fc0000001888fa9a4043c9ea023e00a793d404fd4d2027e4e9013f25290a7800100000000000000c80377e52dbfb0000006243ead1313f56c98a7a9f404fc55a427e0000280104a00000032001be9ff69a4000001890f99394053cc0000010000000000064003ff77edfd0000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,60),(2,35)] 0 38 50 0x33a90b79294853ccfa42be13feffcfa37fe000000c49bc57a423e7fbbfd3fecfd8000003111f0a19d8493c94a429e16f8f7cfba7de000000c487c210f33a88a78229eae9310f34ffdff97f2e84000001888fa9a4043cd12423e6689211f0c5bcce2229fffbff57edd98000003111f333a90b79a94853cd4a429e6c9016f33a90b79a54843ccea42de695210f08fb7ffd7fa7f000000624de08a7df0fe5beb5f6000000c447cd4a429e4a5214f005bccda2627fffafe77edfd8000003111f33a90b799f4857cc94a429e489211f33a90b79a94853cd2a421e9ffb3f1be97d8000003111f37c88a793e4453cd2a421e10a791a484fcd2a421e1806ffdd7f7f2000000c483fef7befa9bfb0000006223ea69010f332808799a404fcdea229e6f5114f33a90b7ffeffcf3b7f4000000c447cc214f0853cd2a421e10a791d485bcd2a421e675216f30d59a888fcd2a421e96d1fe7f297d8000003111f156909f8ab484fca2a027e675216f534808799d405bca0a021e695210f53e90afff2fe5eab7f6000000c447ccea42de67d215f28a809f8a54843ccfa42be489211f33e90afaba4c43cdd2229fff9b95fcdfd0000003111f45e908f9a444043c8ea42de4f9014f168989f862deffbff71edfd0000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,60),(2,35)] 0 50 61 0xc52a421e495210f0a21e8093c94a429ead1313fdfcbbbff6fec000001888f9a94853c4fa42be179ebfdfff3f6000000c09bc8fa42be469013f0fb75feffd2ef000000644de10878a94853c5b2629e2d1313f4fbd7bb6f2e8c000001888f9294853d4d2021e475216f0843c54a429e88acd4427ead1313fffdafbff2ecc000001888fa254843ccd4a429e295210f2868087ac4ffb67ff5fb6f000000644de4a5214f23a90b791d485bc3ff9dffcf6fe4000001911f9ddc4f5feb7f6000000c447c94a429e515013f534808791d485bcc8ea42de6a5214f15e908f8a94853d145d2c8c43fff796bfc0fa0000006223e675216f34a908785fabed7fe9ff0000003021f25290a787dbbef7fe9778000003226f15290a7a7ee7bdfeb5f6000000c447c8cd12229e489114f48880879224453c8d2027e10a79a24453d0d12229e689114f15290a7b7ef5dc5b7e0000000c447cd4a429e685114f534808793d4047c90a229e00b7a9a404fc90a229e2a5214f3fbddd94b6fec000001888f8ab484fc55a427e675216f34a90879294853c92a421e695210f15290a799d485bc216f4fc9be9ff69ac000001888f99f4857d4d2021e10a78a54843cd4a429e695210f33e88a7aba4c43c52a421e9ffbde7f0df08000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,60),(2,35)] 0 61 71 0x125290a786ffb7fd7ec000000003226f7fdffbfd6000000001888f99b14d088f9294853c214f14a9087efeffdfdb600000000c447c4d8a68447c55a427e895210f25290a7920404fcc55a427fed1ff7fe9e00000003111f123e90af8ab484ffef7feffd3e00000006223e2a5214f25290a7945404fc932023e47d215f23c809f8ab484fd52a421ffb9b95fcdf80000003111f45e908f99404053c8ea42de4f9014f156909fbf6ffdc7b7f0000000c447c55a427e210a79a7faefdfdb7f0000000c447cd12a421e295210f082208114408a0000006247e2a5214f3244908f98a54843d5a2627e7d17f5feded0000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,60),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,60),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed60 : checkOwnerSeed 36 60 = true :=
  Free.cover_seed r36 (by decide) top60

set_option maxHeartbeats 0 in
abbrev top61 : Free.Cover 36 (Cert.seedSt 36 61) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,61),(2,35)] 0 0 40 0xc582423e46d013f33c90b78b04847c552429fbf7fefbd1fb0000003111f325490a78b04847c3dfbf7efd6bf000000191178421e108787df3bfffc9e70000003226f44dfbf765e6fd0000001888f8aa4853c9fa023ea69010f23c90b787ff5fdfed5eb0000003226f160908faba4c43feeffcfba3f60000006223e62a9214f160908f8029ea6d010f160908fa454043d222021e4ed013f160908f8aa4853c36bb7fffcc7e800000181378421e10afa2b44c4ff5ef5d8c13740000006223e62a9214f14c908798a64843d176ffdffb9e60000006223e66299210f24c90878b7405bc9ca027e2c1211f57498878bdfbbbe75ec000000c447c215f548809fa9b4043c215f41bbfb7feedd8000001888f8a64843c532421e622e1013f316c98a786dfdbdf7764000000c447c582423e10b7842de009f9364c53c216f085bc9b2629e10b7819debf577ac000000c447c522027e485013f23680a78aa4853cc582623e077f6efddf20000003111f0c53c3013ff7efeed8000001812793a4053c0008400800000000064037acff9dfb0000003121f16c98a78aa4853c9d2027e4d9314f00000801002000000190055fbfd57e4000000c487c90a029e47d014f23880a7ab8404fc9ba029e4d5014f160988f8b04c47c0004000010000000064007dadfd85a0000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,61),(2,35)] 0 40 52 0x662c1211f160908fa9b4043d22a021e2c1211f160908f8b04c47dde5f9dfbbb60000006223e6c1211f35490a78b04847c49f2029e6a9214f14c908799f4453ffadbd7abbf60000006223e6c1211f160908f8b04847c8f242de46d013f160908f8b04847ccf2229ffe7fe53d9fb0000003111f330847ccd52429e681215f35490a799e485bc211f368989fa6bdefa7e65e4000000c447cccf242de679216f3534808792a4853ccf242de08a7dfd7787f77ec000000c447cc582423e2c1211f34c9087999e485bcc5db08447c216f34dd9df77eeb48000001888f8b04847c562427e6a9214f33c90b79a04857ccf242de22c1211f160908fa5dc77adf57ec000000c447cc9fa229e666fd114f14c90879b04c47dfef7df79be60000006223e1ff5efdf6f6bc000000c89bc016f34c908793e4453c9f2229e2c1211f160908f8b04847cdf2229e299210f4ffbd766cee18000001888f8229e679216f0853c211f0453c582423e08a79ffdd7af367ec000000c447cd4f242dea6d010f25490a793b404fcc552429e6f1114fbfbbf3f26fd8000001888f98b04847c562427e681215f24480a7998b04847cdb2629e5f5f6ff95fb0000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,61),(2,35)] 0 52 66 0x18b04847c562427e2b1213f24480a7998b04847caebedffabe00000006223e64c1211f004fd10242be2b1213f160908feedffbef47e0000000c447cc952429e4b1213f0cfafffb79bd8000000644de4a9214f25490a787dd3bfffd9e40000003226f4debf765eefc0000001888f8aa4853d4da021e2479216f0ffcbfbfdbbd4000000644de2c1211f5749887fd9ff9f767e8000000c447c582423e2c1211f158909f9224053c582423e2c1211f1315490a7842de299210ff89fb1fee758000001888f98aa4853c532421e6299210f4ddaff7feef98000001888f999264843c932421e2dd016f15490a78b04847c310fd7b7777cefd8000001888f8b04847c552429ea6d010f15490a7a7ddddbff77ec000000c447ccd2a229e2c1211f53680878aa4853c210f34c9087842be67f73effc5bb0000003111f334888a79a44453c582423e515013f160908f93e4053c8f242de299210f085bd5d2621fd675afd5deb0000003111f160908f8229e08a78b04847c114f30c53fdefcddfbbf40000006223e689114f24488a79224453c45b1f8ffefcdffdb9e0000006241e689114f0ffebef7fb3de0000006241e2c1211fffbd27fcefd8000001888f9214453c582423ea6d010f34c90879a64843c90a229e9ff57aff55fb0000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,61),(2,35)] 0 66 71 0x582423e8b1213f44c908798b04847d182423e773feffd4000000003111f133bfbdf7fee800000001888f87bf7afdfbd000000003222f25490a792a4853c582423fbf7beefdd800000003111f25490a788b04847c582423fdf77effd9c00000003111f10853c582423fef7fefedde00000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,61),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,61),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed61 : checkOwnerSeed 36 61 = true :=
  Free.cover_seed r36 (by decide) top61

set_option maxHeartbeats 0 in
abbrev top62 : Free.Cover 36 (Cert.seedSt 36 62) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,62),(2,35)] 0 0 40 0x15690a79224053c95a429e485215f0ffddbffd3bb8000000644de10879fbbfd3fe67d8000000c447c55a429e66d010f238809f9214857d60262be6e5114fff7fe7bd6fa0000001888f992b4853c53a421e29d210f15690a79274843c5a26fcff1df55be0000003026f25690a792b4853d55a02de0fabfd7fe97f0000000c087c53a421e29d210f14e9087ac04c57ec9df0fd692c0000006223e62c5211f162908f8b14847c95a429e471213f0853c90a42be2ad214f36e88a79b74453cd5a429f7ef7dc5b9e00000003111f15690a78ab4853c95a429e00a79274843c922023e49d210f14e90878606b77f5f4e60000003120f36a88a7bf9b95fcf3d0000000c447c215f0857c53a421e10878a74843d20262be10af9fbdf7fe5598000000c447c53a421e6229d210f333e90b78a74843c53a421eb01315f53e90b78fbdf776f208000000c447c55a429e481014f0853d10a42be4ed014f14e9087a8ba59188787bdf7f4d758000000c447c53a421eb01315f25690a799244847cc53a421e29d210f032febfded30000001888f8a74843c5b2629e24e5013f033feff5efb0000001888faba4c43c8f2027e6ad1313f5749887aba4c43c05ffbbf7ac40000006223e4d9314f156e809f8b64c53c004800800000000006400dbdfbadf40000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,62),(2,35)] 0 40 52 0x6ad214f54c809f891f485bc2fe6fefddeff000000181278421e6ad214f0801870e1c3840000006045e67d216f48098aff7bf76de7518000000c447cd6a427e6ad214f33e90b79a74843c56a02de6ad214f34e90878a74843c114f33e88a7f937d3fef358000000c447cd5a429e285215f335690a79ab4853cd22423e29d210fff67e3fd6fb0000001888f9ab4853cc214f314e9087ffbbf6f6f7d8000000c447cc016f33e90b793f4053c28472124f34290af9ab4853cd5a429e671114f47f7f6edd0f90000001888f86b4e4447e216eb777bab5d8000000c487c210f35690a79ab4853cd5a429e66d9314fff7fed7cea10000001888f9ab4853c213f38088a7a9c484fca2a027e501114f28088a79a9c484fce02229fb47f9f6adf60000003111f334e90879244053c8a32085fdf5bf7eb7c0000006049e6ad214f18098afbfb777eef7d8000000c447c214f34e90878229e08a78429e69d210f0453c114f33e90b79f7bbf296d7d8000000c447c9ea229e485014f34e9087a464043ccd5a429ffebf9debdf60000003111f324290af91f485bc8fa42de2ad214f37888a7a7fbff71cf7d0000000c447cccfa42de67d216f0ffdbfebf7bb4000000644de685215f25690a799f485bccfa42de7dc4f5febdf60000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,62),(2,35)] 0 52 65 0xab4853c912029e499011f24290af87faedffebdd80000003226f162908f9fabfd3fee7c0000000c447c55a429e2471013f24290afac04c57ff9ff9ef7be80000006223e6485215f54e908792b4853c95a429e471213f0853c90a42be2ad214f54e90878ab4853d4fa42df7e77dc5bde00000003111f53e90b78ab4853c55a429e00a79274843c53a421e4ad214f24e90878ab4853fe17cbfd7bec0000006223e2ad214f15690a792b4853c912029e49d210f248808f91f485bc53a421e18187effff798000000c09bc55a429ffe4e57f3df40000003111f15690a7a214857c8fa42de10878a74843c55a429e901315f58098afffb9f7fe5598000000c447ccd232021e47d216f3ef7beefdefb0000001888f9a54453c55a429e49d210f0853d10a42be69d210f15690a78602fbeff7d560000003226fef79efe9afb0000001888f9a74843c2ff3afdffe5f000000189079a44453cc922229e629d210f58098affd9775fef6d8000000c447c114f34e9087845ef2df97dca0000003121f3828087845ef2ff93dca0000003121f0c53fdcfdbfd7bec0000006223e69d210f25690a799a74843c53a421ea85215fff7faefdeb30000001888f9a74843cd0a229e6485114f0bec7f73fb9fc0000006243e7bebf9ff9df60000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,62),(2,35)] 0 65 71 0x113a421e89d210f44e908792b4853ccd16a427eb47fdffac000000003111f44e908792b4853cefdbfbff7a000000006223e2ad214f328280a78027e00a78ab4853f3dffbcb7b000000006223e4ad214f15690a78ad484ffbdffbff7a800000006223e600a793f404fc8fa42de2ad214ff77fee3def00000001888f98ad484fccfa42dea2376dfbf7fdf00000003213f15a909f92b4853c8fa42de2b5213f0d68299af01200000006041fd44f5febdf00000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,62),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,62),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed62 : checkOwnerSeed 36 62 = true :=
  Free.cover_seed r36 (by decide) top62

set_option maxHeartbeats 0 in
abbrev top63 : Free.Cover 36 (Cert.seedSt 36 63) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,63),(2,35)] 0 0 41 0x18ac4853c91242be1572f5ebc72f0000000c08bca2a027e200a793d4053c210f0843c562429e1035fff7eb7b0000000c483f7bdc6f45ad80000006223e2b1214f25890a79a0485bca2a027e10a78a84843c3064e9d3a64600000018917a7f772fed77a0000000c447cc562429e489215f0d9258887c562429e489014f127286014f25890a793d4047c8ea027e1ff71fff8b7f0000000c08fc562429e2b1214f15090879c04c57d53de65eda180000006223e2b1214f54090b78b24847c013f30d71d888fc90242de10879ff47a7fcd7b0000000c447ccc90242de505014f27a809f920485bc542421e7bdffbcb796c0000003111f1509087842be10af842be00a798ac4853c215f0857c542421e10afbe77e7ec43b0000000c447c010f25890a791d404fc9e2029e00878a84843c542421e2b1214f3efddf78ab60000001888f842de10b7842de18f77ffbcf6f0000000c89bcc216f150908798a84843c36496221f164fd6fbed40000001888f8ac4853c91242be501010f0843c5ba027e2b1214f0d71d888fc562429e2a1210f0affdff96420000001888f8b64c53c013f125890a7aba404fc5b2629eb01315f06f7d9fbcb60000001888f8a6404fc013f24090b79364c53c9c2029e2d9314f02fecffbaf20000001888f8a84843c49e2029e1006ffcddf780000000c093c0101000400000000064017f3fd5de80000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,63),(2,35)] 0 41 55 0x35090879a6404fca2a027e08a78ac4853cd92423e18a7fb7f27fdd7b0000000c447cd62429e2b1214f24488a792c4853ca02029e489114f085bcd12229fd5ff1f77dac0000003111f334288a79a14453cd0a229e6b1214f25890a79214453cd0a229e1ae3b111f8b64c53cd0a229f48ffbdf55e80000003111f350908798429e62a1210ffeff8fdbef60000001888f89c04c5bcd2a225e20040000400000000320020022000400000018b76ef2ef67d0000000c0dfcd0242de515013f07fb7e6f6f8f80000006049e6b1214f0857cd62429ffcffb7f5cec0000003111f335890a79a14043cd62429e701014f07f9f9f7bf3f80000006049e6a1210f34090b7ef6eeed5f7b0000000c447ce12229e709114f24880a7945404fcd62429e2a1210f14090b7860dfff1ffde00000003124ff8fedebbcf60000001888f92c4853cd62429e65fdffbef7de40000003111f38088a79404453ca2a027e681216f338088a7ff7bceddf7b0000000c447cd0242de08a78429e08a7842be08a7ff6fef6df3b0000000c447c9f2229e17b3fddf6e7f0000000c087c8ea027e6f9114f37c88a799ac4853ffbff6daebd00000006223e6f5114f37a88a78029e17b7fef7bf5e0000000c093c9ea229e6a1210f35890a78421e2c9211f37a88a79f77da3f8c7b0000000c447c562429e2b9213f15090879a0485bc9b2629f3dffbff7cec0000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,63),(2,35)] 0 55 67 0x15890a78ae484fc542421e2a1210f1509087cb7feffdf380000000c447cc010f15c909f8554bd7af5cb00000003022f28a809f88029e00879a84843c562429e2b9213f48098afed7b8de9b580000000c447c562429e4b1214f2509087945404fc214f15090878608bee5f70e80000003221ffcee5fdbef40000001888f8ac4853cd0242de2a1210f0053cc35c76223f24090b78421e2c9211f3fe0f4ff9af60000001888f99920485bca0a029e009f920485bc542421e7bd7fbcb7d6c0000003111f35288a7a224857c542421e515013f125890a785dcbef7f79f80000003021f15890a78a84843c216f15090878a84843f795f67ef8480000006223e2a1210f28a809f8ac4853c014f315890a78ac4853c562429e2a1210f1509087fe77e7ec47b0000000c447cd42421e289215f24090b791d404fce0a021e2a1210f15890a7fd7bef39f7b0000000c447cd32229e681216f15890a79a24857cc92a423e2a1210f3150908786c92c443fec97adf7de80000003111f34a88a79224857c91242be10879a54453c562429e695114f34090b78ac4853c542421ff5fbbff2c840000003111f34090b7945404fc4962429e491114f44490af9a44453c522229ffdedb3f796c0000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,63),(2,35)] 0 67 71 0x19b453088f892c4853c30c9ea193c0000000019127842bf7dffbdf7c000000003111f3325890a792c4853c013f16e808f9af7fed39f600000000c447c562429e00a785cdffbdffd400000003024f24090b792e484fc542421e10878b24847c572427fddf68ff31c00000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,63),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,63),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed63 : checkOwnerSeed 36 63 = true :=
  Free.cover_seed r36 (by decide) top63

set_option maxHeartbeats 0 in
abbrev top64 : Free.Cover 36 (Cert.seedSt 36 64) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,64),(2,35)] 0 0 41 0x15a90a787fbf7efdb9f00000003222f24480a792d4853c9ea029e6ed114f0857ef7eeff97b900000006223e62b5214f0857d50a42de10af842be1fabefd7f76a0000000c88fc215f15a90a7842be19e4befdf3680000000c49bc215f33e8087870d2404de4b5214f25a90a7842be10af84fcec047e1eedffff357a0000000c09bc215f0857c56a429e2b5214f085bc10d7bf7feeec00000018137a00301bb0160000000c447cc9ea023e2cd211f324290b79b94453ff7fef795bb00000006223e10af842be2b5214f0857c96a429e10af842be10b7861bfffaff1580000003226f75dfaf77aac0000001888f842be10afaa1485bc014f0053c54a421e4b5214f0857c215f15290878a94843f95f8bfde1b00000006223e2a5210f15a90a7992d4853c96a429e10af842befbcf6fef4d80000003111f150809f842de10b7842be4ed013f0857cf7e6fedfab00000006223e10af842be10af8ad4853c9da027e2a5210f0857c215f1cb7bff7e480000001888f8af484fc215f0857c204ffb7fdaec0000001810f8027e4ed013f34290b7842de097f3fef9580000003111f0857c912029e2200a79414043c30567eb3f4840000001910f862be0bf7736fdc00000003111f148809f842be10af890bd6100a7842be22e99c621e03ff3ceddd00000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,64),(2,35)] 0 41 55 0x19ad4853c114f0857cc114f0857c114f0453c114f0453c305ff5dffee0000000189078229ebaee7fe2d800000003111f0857c215f0857c210f15a90a7feffcfe9f760000000c447c215f0857c215f0ff7be5fff3e00000006241e6ed013f0857cd4a421e186ffebbff740000000c483fd7da7fde3b00000006223e10af842be10af9a64847cd0a42de6610af9a1485bcd4a421ee3af5fef4d80000003111f0857c215f0857cc54a421e10affeffdbd3f720000000c447c216f134480af842de0081008001000000031fdad3bbfeb40000001813f842be6b5214f0857c215f0843cc114ffddfbdb3ee80000001888f9842be10af925404fc215f28488a79842be4f8fe3defdd00000003111f15e909f9842be10af842be00a78a94843c9fa029e705010f08377efdfbb300000006245e737c7eafdd80000003111f0453c214f0453c215f27a80a78421e08a7842be10affefddb59b720000000c447ccdfa229e10af842be4fd114f0857ccdfa229f7bd7778fdd80000003111f3352908793e4453cdf2229e66f9114ffdffbde76e80000001888f842be10af842be17abfddfae7e0000000c087c215f37a88a7fe9f5fbbf760000000c447c215f15a90a78421e10af8421e610879a1485bc9da027e1087842de699bf3ee79580000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,64),(2,35)] 0 55 70 0x2bd213f154809f842be4bd213f25a90a79294843eb7aeefdfa000000006223e22a5210f176809f8af484ff77fef7ddb000000006223e10af842be10af9224053c215f176809ff69f5fbbf700000000c447c215f15a90a7842be10af8a94843cca2a027e4fd013f176809f8a94843c216f344df9f77ca00000001888f8ad4853c3d9fbbffdab8000000191379224053c96a429e00878ad4853c215fb9fbbfe7ee00000001888f993d4047c54a421e6485216f1529087fe7fdef2f760000000c447c215f0857c56a429e10af92d4853c215f0857c215f085bc30d7ffd7fcac00000019137baafd7bbd560000000c447c215f0857cd0a42de10af8029e2a5210f25a90a7842be10af8a94843c54a421fca7c5fef4d80000003111f15a90a79224053c013f27a80a7842be10af841a3ffd5f1c00000003126f0857ff73eff9fa100000006223e4b5214f152908792d4853c2fdedbf77efc0000001813798a94843ff7beeddfba00000006223e4a1013f24290b7a9e4043c215f276809f842bffbe37f6fdd80000003111f34c88a7842be10af842be499114f24c88a79a64453c215f0857f72ceffdf9a00000006223e610ebcfde7e600000000c487cd2a229e10af842be495114f28a809f9254453cd2a229e10b79ca5ecffbe560000000c447c215f24480a7888029e10af9a44453c56a429ffbf5736fdd00000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,64),(2,35)] 0 70 71 0x25a90a788ad4853c9ea029efbf76fefc000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,64),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,64),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed64 : checkOwnerSeed 36 64 = true :=
  Free.cover_seed r36 (by decide) top64

set_option maxHeartbeats 0 in
abbrev top65 : Free.Cover 36 (Cert.seedSt 36 65) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,65),(2,35)] 0 0 45 0x64a5013f0053c49f2029e6fd114f7bf777cfed80000001888fa244857c942027e66a9210f1549087fd7dbff5f6c0000000c447cdea229e6f5114f327a88a789bc404fc210ffaef1fe7ed80000001888f8b0484fc932029e495013f15490878ae4853cc552421ef7f6efd7da00000003111f3160909fa244857c552421e499013f0053c552421e515013f25c90a79404053c5ba02de2a9210f085bcdda229e6ed114f2bbe1dada180000001888f85f6bfff5ddf00000003023f252809f8aa4843c972429e22d1211f27c80a78aa4843c552421e6e9114ffbd767cee180000001888f8b0484fc552421e2a9210f15490879214053ca12029e4f9013f1549087aa2485bfadbd7abdb600000006223e2a9210f25c90a78027e2f1013f168908f8637defbef5900000003223fbbfb7feead80000001888f842be210af842be2a9210f15c90a7fdffbef4e6c0000000c447c572429e10b79244053d52a027e10b793e4053c3607e223f7bd67fcfe580000001888f8ae4853c582427e2a1013f1549087924404fc014f3168908f8ae4853c216f154908785fd8ff730c0000000c447c572429ea89216f24a809f8027e4b9214f178809f8ae4853c6ebd7bb7b600000006223e2b9214f24a809f9204053c44552421e4ed014f15c90a781ffb4f6f640000000c447c552421e00a79364c53c210f48098af842be6077effc79a00000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,65),(2,35)] 0 45 59 0x15490878aa4843cd3a229e4a1013f15490879a2485bc90a029e608a78aa4843c216f1549087c5f98ff732c0000000c447cd32229e689216f24a809f945404fc932229e2f1013f34c88a79fdd5af76f6c0000000c447c572429e495114f1549087889254453c552421e295114ff3fd69eded80000001888f9a44453cd72429e2a9210f324888a799a2485bc2dbb6fdb6ed80000001890f8aa4843e4ff9efabb600000006223e08a78b4405bc4114f0453cc114ffbf765efed00000001888f8b0484fcd12229e689114f34488a79a2485bc90a029e6f1013f24488a79dc778ff5f6c0000000c447cd0a229e69d211f34288a79c04053cd0a229e6b9214f34288a7fd5fafd5f6c0000000c447cd72429e495013f315490878a44857f6ffdbfbfa600000006223ea89216f0053cd1242de691215f335c90a78aa4843feefcdd9fb600000006223e66b9214f325c90a79c34043cdf2029e6b9214f35c90a799e4453ccf2229ef7bed79b5900000003111f33e88a79c34457ccfa229e608a7800800000000000000c80800100010000000063f2d7f3dfc500000003037f28488a7925404fc972429e2f1013f38488a79ae4853eeffcfbb7b600000006223e2a9210f330453c552421e08a7fdefbfb3f4c0000000c447c582427e701114f35c90a78029e501114f15490879a2485bc4c46edff6ffb600000006223fa77efd5edb00000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,65),(2,35)] 0 59 71 0x572429e2c1213f25c90a78029e2b9016f160909fb1f7bff7d000000000c447cc94a027e224fd014f27c80a79dfbbbe7f400000000c447c582427e4a1013f33160909fed7dbff5f600000000c447d51242de2a9013f325c90a788bc404fc552421fd5de3fdfd800000003111f160909f9264053c92a027e2a9210f15c90a79b9fdbbf7f680000000c447c4c7e37fffffa60000000602de4a5013f154908792e4853c491242de4f9014f15490878aa4843c319dffffde1800000019137fcebb3e7f0c0000000c447c582427e2a9210f15490878aa4843c90a029e509014f27c809f8aa4843cd1242dfd4debd5fdb00000003111f15688a792e4853c92a027e2f1013f168908f8636defbef5900000003223fbb7b7feeed80000001888f925404fc512242be2a9210f15490878ae4853feefdf7a7b600000006223e62a9210f3315c90a78aa4843dcf7dffbeb600000006223e2b9214f252809f9244053d52a027e4fd014f27c80a786c0fc447ff78cff9fdb00000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,65),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,65),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed65 : checkOwnerSeed 36 65 = true :=
  Free.cover_seed r36 (by decide) top65

set_option maxHeartbeats 0 in
abbrev top66 : Free.Cover 36 (Cert.seedSt 36 66) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,66),(2,35)] 0 0 46 0x10b78b1484fc216f085bc216f34c809f9224053c9fa029e501114f085bc55a421f2bf17f3d9600000003111f31085bcc216ff7fef7ddea00000001888f8421e4f9114f0843cc210f085bfdffbfa3fa400000006223e10b7842de10b7842de10b793d4453c55a421e6f5114f14a90afb96f7febe500000000c447c216f35690879254053cd02021e10a7842de4f5013f27a80a7842de295215f0857c52a42be19beff7ddb580000000c49bcde2229fefc9fd221200000003111f085bc216f24c80a7842de00b7842de4fd014f16a908ff37c7faef580000000c447d532027e10b793f404fc9ea027e10878af4853fdff9fd3bac00000006223e2bd214f0b5bdbdedcb400000006043e1fbf7efdfb700000000c88bc55a421e10af842de19bfffde7b580000000c89bc55a421fef7dff3e4200000003111f0857c216f085bc922029e10af93d404fc216ff4fafddfab00000001888f842de281010f085bc216f314a90affbbf7eafe580000000c447cc49f2027e610b7842be10b7bbff7bcbd180000000c447c552027e10b78029e10b7842de1b141111f8421e10b7842de6fddb59bd200000003111f15e90a7842de008793d404fc216f162909f8888bfbff77f480000000cc43c5f6bff79a400000006223e2a9011f156908793d4047c9ca023e60ffddbbfd400000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,66),(2,35)] 0 46 60 0x624a1114f3004fc215f085bfdfbbde5eac00000006223e2a9013f085bc90a029e10b7842de49d114f0843c216f34e88a7842dfefcdb59bd200000003111f34c88a78ab4843c922029e4f5013f085bc55a421e113f5bfadf500000000c487f5f6bff79ac00000006223e6bd214f35e90a79254453cd02021e10b793d404fc237fd9ffecb00000001891fdafc7fcff580000000c447cd7a429e2c5213f34888a79a44453c922229e210b7842de666fcfbbed600000003111f0453cd32027e501013f25e90a78421e10af98229feefcfd9f5400000003111f34488a79a24453cd7a429e210a79a24453c215f34488a7842dfefdd4dbf5400000003111f085bcd7a429e685114f085bc97a429e685114f085bc114fd77e9ddeeb00000001888f842de2ad210f340808793f404fc016f31569087fbd7778ff580000000c447c55a421e2ad210f1569087842de6489014f3085bc216f33e88a7e3af5bef6580000000c447ce22229e0087842de10a79c44453ce22229fefcdf5bfd600000003111f38688a79c34453ce1a229e70d114f0857c216f38688a7fbf77ecfd480000000c447c114f0453c92a029e08a78029e608a78229fe3f8fdbfd400000003111f085bc216f28288a79a04043c216f085bc902027e505114f085bce0a229eafed66bbd600000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,66),(2,35)] 0 60 71 0x85bc58a427e10b7842de10b79244053c49fa029e2c5213f085bc57e2ff7b0000000006223e6210b7842df6ffdefbbd000000003111f15690879254857c55a421e62ad210fd7fefe9fe800000001888f842de10b7842de10b7842de4f5013f15690878ab4843d8b7bff7f2800000006223e10b7842de499014f085bc932027e10b793f4053c36aa2221fe2f8ff5feb00000001888faa6404fc216f27e809f93d404fc210f15e90a7faff3fa7f580000000c447c57a429e16b7b7bdbd680000000c087c3f6efdfbf6e0000000191178ab4843c215f085bc444dbdffbbfac00000006621e2ad210ff6beff9fa100000001888f8ab4843c216f085bc922029e10b793d404fc216ff47afddfeb00000001888f9aa4453c57a429e610b78b0405bcc55a421faf6c7fbfd600000003111f09db73ff7f800000000624de2c5213f085bcd2a42be16be77fbbf580000000c087c92a027e10b7842de6a5bcffbed600000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,66),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,66),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed66 : checkOwnerSeed 36 66 = true :=
  Free.cover_seed r36 (by decide) top66

set_option maxHeartbeats 0 in
abbrev top67 : Free.Cover 36 (Cert.seedSt 36 67) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 0 40 0x8b44053c45b262be2e9115f116c98af8021e222e1114f27488af8888bb4057c9d222be22d9315f000102000000000001911a234aa2300000000c09fc5b262be2f5110f116c98af8b94457c5ca22be2d9315f1110057ca32021e2d9315f117a88878b64c57c4116f117288af800000080000000000c82aa7d228100000000604fe22d9315f005bc016f55080a788bc4443c91202be511015f178888788b64453c188de022f16c88a788bc4443c12fff9fffa200000001812fc08000008100000000c813e4e990200000000604fe2d1314f110dbe3fc7f83800000006043e2495015f126e88af89374457c449ea625e2ed110f1176888788b74457c016f16c98afc7e480618700000000c05fc5a2629e2fd116f118098b78254173a0b8c00000003024f16a88af8021e222d5115f1110043c5fa22de22d9012f17288878b64c57c5a202be00000100000000000322920ba426200000001813f8b24453c4444015f17c88b788b84443c44592229e2200b78b24453c1040000420000000064439b012c8400000003027f415c80a7822de2d9315f124480879334457c91202be2d1314f111116c80978b34457c0880804010000000064090610d79000000003027f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 40 46 0x6e9112f37c88a79c04457c115f37c88a78229e701115f28088af9404457c4a22221e4f9114f16c98af8be4043c44e0222be6f9114f4806bfaea00000000180bf89bf4457c4dfa22be6f5114f0443c4110f0057c4110f0443cdea229e1f7efdf8f7600000000c08fc4dfa22be6f5114f000040000000000001921479ee45200000000c09fc4110f384888788893e4457c4df222be6f1114f17280a788bc4453c00024000000000000658f7253531c00000003027f137a88af8ba4c43c16bbbddd6ee00000001811789c14443ce0202be223dddffecfdc00000003114f16c98af89bd4457c440000140000000000065553fd5468800000003027f16c908f8b04853c582429e2d9211f16090a78a64857c5b2423e2d9211f16c908f83dd6fffa5dc00000003024f24e809f9244053c014f10853ca12029e505014f28080a78421e2ed013f0bbdeffee7b800000006047e2b1210f16090a78b04853cd3242be6f1114f16090a784123c080200000000c447c582429e1d6ffaffee400000000c89bc582429e172ff7ffef500000000c09bc2615baadd4600000001890f87d3f6bbfb8400000003226f16090a78ab404fc014f0043c562421e685010f24880a78029e489014f1589087921404fc4e02027e4fd013f27c809f8bc404fc9ea029e2b1210f0857c582429e1b2add56ea300000000c487c5da229e028048424800000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 46 57 0x9a74453cd2a22be695115f1609897883dfbb7efdd800000003023f11116c98af89a54457cd5a225e0002040000000000032e09c90ffe000000001813f91a04443c512021e2e9310f11408887889a44457c44110f0000002020000000019677d58ccc600000000c09fcd4a225e701316f0043c4115f0c57c115f35288979c04c5beafc9befd980000000602fe689115f35e80af9224457c17482022f34488af9c2404bc016f000001000000000001953ffd75cb700000000c09fce2a229e685115f38a88a7889c54453ce2a229e200002000000000000326bfec77ae600000001813f822be1f2bfd5fea700000000c48bc5d2621e18b783ddefdfbddc00000003025f04bc07a03f0000000006045e0087889c04043c43ebf7efdeae00000001891f889a04457d512229e000400000000000003260e5e7d8c000000001813f9a14453cd2a225e289010f34288a78889000000040000000000cb3beedd5eb00000000604fe0f5fbf5cfd700000000c08fce2222be20f7efedfdf500000000c097c44436f6ffb7fc2000000018917f5f7acbbf300000000c05fc115f0457ce02029e20ba410117800400020000000000cbbf9bf0efb80000000604fe63099c22be319110f38488af89404c5bc91202be501114f128880af89bf4043c1efb77ef6ee00000001812f8c64443c4000000008000000006497fa41f90c00000003027f38288af89bf4453ca2a221e685112f0043ca2a221e705115f107bdf7fdbeb80000000604be2705115f18098b79c14457c40000010000000000064974b6e4d0c00000003027f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 57 65 0x22d1014f15a88af8822de08b7822de008782f134043e18b78862de218b78b74053c44116f16480a7800081000000000000c8069be078080000000604fe2d9315f150888792c4457c44572229e24b1115f0e1208093c015f116c98af8021e2d9315f15888af8ac4457c0000804000000000064dd4492599800000003027f16c98af802de24ad115f134c80a7891137bff7f7f600000000c457c455a22be208af8bc4057c5b262be2c5112f045be040000040800000006498b199951000000003027f160889787977efdfbd400000003123f16088978c04c5bc4010f24a80af9244057c44982625e22a9115f10043c582225e208b7800000010000000000caa8512f95100000000604fe6ad114f35688a79a94457cd2a221e6ad114f07bf2ffff5b80000000604be689010f1125688a7883d7abdfbf4c00000003023f35688a7889a94457c4d5a229e13921ffc0400000003017f114888879a84457c010f1125488a789a84457c45b262be6a1115f11000000820000000001935d1ceb06300000000c09fc110f0c43c4110f12408897888c6405bc110f0443c110f8100000102000000019122bffc92400000000c09fc505b262be2489015f138080af889a64457c00808040000000000654f873e4e9c00000003027f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,67),(2,35)] 0 65 71 0x592427e2b1210f164909f92c4053c96a027e2c1011f164909f9284053c010f258808f89264857c44213f26090a789404053c210f178809f93d4053c36bfbe9fcc00000000191378ac4843c592427e1b7fefff6e000000000c89bc180246110000000006223e22d1114f0c5bc3ae7efdfbe000000001891f88021e491015f0057c314f16888a789424057c010f15c88878822de2d1314f116888a7800020000000000000ca83581b15000000000604fe2c5115f16288af8aa4043c582025e22b5110f12548097889464043c9d2025e22d9315f15a88878b14457c85ba02be28000200100000000032038ae48c0400000001813f86d524049e22ad110f0c5bc57a22be224bd115f11105d278097c443e7f7bfbcec00000001891787cfdfbf7e5c00000003123f156888788b64c57c58a229e00800000000000000324099727c8000000001813f8b44c53c552221e2c1114f15488878b04453c582229e22491015f25c88af9404057c445e202be22a9110f216898a78ae4457c000100000000000006550497d268000000003027f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,67),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,67),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed67 : checkOwnerSeed 36 67 = true :=
  Free.cover_seed r36 (by decide) top67

set_option maxHeartbeats 0 in
abbrev top68 : Free.Cover 36 (Cert.seedSt 36 68) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,68),(2,35)] 0 0 49 0x1ab404fcd42027e2705014f38688a79c34453cdea029e70d114fdfdbf547e400000001888f8b14853c56a421e709114f38488a78b14853ce12229e2509114f89ebfc7fec00000001888f9c14453c932029e10879414453c58a429e16fd9ffbbe600000000c49bf7beffcbb3000000006223e69d215f37a80b78029e1087aa8405bc210f0db308483ce02229fbf76de7d1800000003111f15a90878027e12ffdf7efb600000000c093cdfa027fb777febfd800000003111f15a90878b14853c114f27c88a7929404fc942027e4f9114f27c88a79214053c4a02027e505014f27c809f9be4453cdf2229e2c5214fd633162d6800000001888f879dffffcf1800000003226f16290a798423e66f5114fcbfaff776c00000001888f8b14853cc4f77efedefb000000006223e6689014f28a809faa5485bc58a429e6ed114fdffb8f7de800000001888f8b14853c215f0857c942029e10af89424053c215f16290a7e6e57f3f7400000000c447c56a421e2b5210f16290a792b404fc942027e505014f15a9087e3adffbfb400000000c447c56a421e2c5214f0043c56a421e264fd014f085be3fcff56eb000000006223e499014f24e809f9464053cd3a42be2b5210fdff9ef7fc800000001888f8b14853c53a42be649d013f117e809f8bd404fc9e2029eb3f1feb7c800000003111f34a90b78a8404fc4a0a029e2b5210f16290a7842de3df77efc5000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,68),(2,35)] 0 49 65 0x58a429e2c5214f25080a78ad4843c4a12029e2fd013f16290a7e6e57f3ff400000000c447d52a42de2b5210f15a9087928404fc4013f17a809fcd3dfbaff600000000c447c56a421e2c5214f0043c56a421e264fd014f15a9087c7b9feadf600000000c447c932029e49d013f28c80a79a74857c552229fbf73deffd000000003111f35288a79ad4843c214f35288a79ad4843c94a229fbdb7f4dfd800000003111f35088a7a274857cc942229e22fd013f25088a78ad4843f67a3fd6fb000000006223e69d114f250809f925485bc4a1a029e505014f34e88a7efb9babff200000000c447cd8a429e699114f25280a78ad4843c4932229e0ce0866bc1400000000c083c7f2ff5efb000000006223e499014f26290a799a54453c56a421fbff37efd9800000003111f37680b78029e6a9211f0843d18a429e691114f0453cd22229fbff4fe7d0800000003111f0453c114f34e809f8229e6dd011fdfe97f77ec00000001888f9a24453cd12229e489114f24488a79a24453c56a421e167efdfbf5600000000c48bf7fccbdfab000000006223e4685114f34288a79a24043c56a421e2b5210f36290a79a14453c216f9be9df79ac00000001888f9a5485bcd32029e49d013f0053cd12427e2705014f344909feefca5b7f600000000c447ce2a229e715114f34480a7945404fc912427e10a79c54453ce2a229e715114f34a90b7ef7dc1bfe000000000c447c56a421e16f9dfcffe600000000c487c214f17e809f8229f9ff7f2f7d800000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,68),(2,35)] 0 65 71 0x2cd213f17a80b78029e2d5014f35080b78421e2c5214f0d7ffbbffc8000000006447e695216f5fbb6f3e8000000001888f8ad4843c582023e10ffdf7ffb400000000c093c5fa027f3777feffd000000003111f16290a7992a4847cc56a421f97f5fefed800000003111f16290a7989eafdfdbff600000000c447cc93a42be515013f54a90b78b14853c53a42bfb7f71effd000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,68),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,68),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed68 : checkOwnerSeed 36 68 = true :=
  Free.cover_seed r36 (by decide) top68

set_option maxHeartbeats 0 in
abbrev top69 : Free.Cover 36 (Cert.seedSt 36 69) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,69),(2,35)] 0 0 50 0x1c44453c010f38888a79c0404fcd3242de77fa7f5f79000000003111f352809f8b4484fc4dba02de699216f38688a78b4484feffdb736f2000000006223e2b9210f0453ca12229e489014f15c9087842de15ffcf76fe400000000c49be5fdebbfd2000000006223e2c9214f0843c210f28288a789414453ce0a229e6dedfcff9000000003111f0043c013f168909f9424053c016f28088a78b24853c54242bf7fefad399000000003111f168909f9bf4453c5a2427e009f9294053c010f28880a7940404fcdd2023e4fd114f27a80a7825ffdffbd9000000003026f1797fa87c800000001888f9324853c93a029e26f9114f27c88a79be4453cdf2229f7eefed979000000003111f15c90878bd4453c5a2427e4ad013f3328280a793d4453c5ea229e5daffccf9000000003111f168909f8b4484fca32029e2c9214f0043c5f2027e2f5013f15c9087dffbb70de400000000c447c982023e662b9210fbfb7fefdc800000001888f86c16404de4ad014f25280a78029e2d1213f168909f940404fc5a2427e76eaff1f59000000003111f15c9087925404fcc54242be10b78ae4843effddfbf82000000006223e2d1213f168909f8ae4843c94a027e2a9016f168909f8b4484fcc7bdfbafe2000000006223e2c9214f160808f8b24853c592429e4c9214f168909f8ae4843c9f2029f5f2f5ddf9000000003111f0043cc54242be7feffdff8000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,69),(2,35)] 0 50 65 0x1294053c010f26490a7926485bc013f27a80a78b4484fc216f34c90b7deeb7e79a400000000c447c572421e495013f335090af8ae4843c572421e2b9210fbef77efe0800000001888f8ab4453c55a229e2b9210f25688a79aa405bc95a229e2d1213f31e77eebfc800000001888f9aa4453c952229e4a9114f26490a78b4484fc952229e4f9014f35488a7d7cbd777e400000000c447c582023e600a79424053c94a229e2c9214f168909f9dfcbfb5dc400000000c447c5a2427e0087928404fc942229e4a1114f35088a7df70ff7fe400000000c447cd3a229e2a9013f27a808f8ae4843c215f168909f9a74453c5a2427e69d114fbde7fcfc0800000001888f8b4484fc5a2427e2b9210f156809f929404fc45a2427e2d1213f27d3faffc800000001888f9a54453c5a2427e1346709379ab4847c5a2427e6ad211f8ff5feffc000000001888f8021e709014f37c809f9a44453ceffdbfaf72000000006223e08a79ab4053c114f0453c114f0453c114f35c9087df3bbf3fc000000000c447cd92429e489114f37680b788ae4843c2bfdfafff88000000018907dfb3cf7fe400000000c447c44467bdf3effa000000006621e6109f9c0404fce12c2185b00000000062748e91d21000000003021f168909f9a6485bc016f15c9087993e404fcdf2029e4c9214f16490a7de5bf753e400000000c447c114f0043ce12029e10a78429f7fcfedfe9000000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,69),(2,35)] 0 65 71 0x21e009f8b4484fca12029e4fd014f168909f8b24853c54242be7fefadb98000000003111f26490a79274053c45a2427e2d1213f168909f8ae4843e7ddfdb6f2000000006223e2b9210f168909f92b404fccca0a029e2e1211f168909f8ae4843cbb5ff99f2000000006223e2d1213f168909f9464053c5b2029e00878be404fc5ea027e2b9210fb7f76e1fc800000001888f9304047ccc572421f776ffdff9000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,69),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,69),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed69 : checkOwnerSeed 36 69 = true :=
  Free.cover_seed r36 (by decide) top69

set_option maxHeartbeats 0 in
abbrev top70 : Free.Cover 36 (Cert.seedSt 36 70) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,70),(2,35)] 0 0 51 0x715114f35080a78889c54453d61222de6ff9b6bf54000000003111f38888a79a84053c4210f35e90879c44453ce22229e6cd214f7beff8bb2000000001888f9b34853cd9a429e50d114f0047cd52027e50d114f138688a79b95fcffd000000000c447ca12229e10878421e2108782586ac1560000000003021f0843dfcbfd3be8000000006223e2d1014f35e90879414453c014f005bc214f35e90878af4843cd7a421e69d216f7bee2d7f0000000001888f8221e2e1111f16c98af862de501115f044bc9d2225e26e9112f374889789be4453cdf2229e000140000000000003244f71c378000000001813f93f4453c010f248809f89bf4453dff9ef77e8000000006223e2c1011f154809f802de00b7802de6ff4ffb9f4000000003111f37a88a79bd4453c57a421e2cd214f34e90b78941404fcc9ebfd7de8000000006223e610af8029e2d1014f26690a7842beffdc7bf74000000003111f16690a792b404fc014f11005bc59a429e138afc57e0000000000c487def3f77d28000000006223e10b7842de008788924404fc57a421e210b79bbf296df5000000000c447c57a421e2b9013f154809f941404fc372b2221f6eeffdff2000000001888f8b34853c55a027e2bd210f1328280a78af4843cff3fd5be8000000006223e2d5213f24a80a7888bffedeff6000000000c84fc210f16690a78b5484fc5aa427e6ffdbf9f40000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,70),(2,35)] 0 51 67 0xc94a42be00a79284047c99a429eabd210f77ee3dffa000000001888f9284053c93a42de22bd210f16690a7842de1bdf7ffb75000000000c89bdefbbf7e28000000006223e2bd210f15c808f8021e22491013f15e90878927485bcdd794b6fe8000000006223e2b1114f154809f941404fc37efff6fda0000000018907b777feffd000000000c447c59a429e4ad114f15e9087899414053c114f15e90879fa7fab7d000000000c447c952229e495014f25488a78421e2cd214f16690a78b34853cc59a429eff5bf9f40000000003111f35288a79284053c014f135288a7b7e7beffd000000000c447c59a429e10a788af4843ddfbfb7fe8000000006223e69d114f35290af9928404fca1a029e2cd214f27c80a79a74453d9f8ff5be8000000006223e699114f052e4cb9728000000006045e699114f15e90879264453cd32229e699114f085bcd32229edf47fbcd4000000003111f34a88a782efdbfdfbc000000003024f24a88a79ac405bc210f34a88a7847efbf7dd8000000003121f34e90b7847efbf7df0000000003121f7eedbcfa2000000001888f802de691114f35080a78029e226a5215f7f2e5dffa000000001888f8af4843c4457a421e08a78a94857dffb9f7ec8000000006223e6a9013f34e90b79c34053cd9a429e16c2485b00000000031748e91d22000000001810f88ba5908b7999a7485bcd4a42be0b512a29400000000313a4748e90000000001810f8429e6bd210f35290af9af4843c214f0dffdfafea800000000644def7dfd37f4000000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 3 [(3,70),(2,35)] 0 67 71 0x552027e0087924404fc459a429e7fcf7bff4000000003111f160808f8aa404fc54a42be2f5016f16690a79afd3feefd000000000c447c57a421e2bd210f16690a7927485bc4a0a027e64f5febff4000000003111f = true := by decide +kernel
  have h : Free.Cover 36 ([(3,70),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 3) (st := [(3,70),(2,35)]) (q := 5) (rest := [23,11,13,7,17,19,29,31]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed70 : checkOwnerSeed 36 70 = true :=
  Free.cover_seed r36 (by decide) top70


end A325480Modular

end

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2.H3 := by
  intro i hi
  interval_cases i
  · exact A325480Modular.seed0
  · exact A325480Modular.seed1
  · exact A325480Modular.seed2
  · exact A325480Modular.seed3
  · exact A325480Modular.seed4
  · exact A325480Modular.seed5
  · exact A325480Modular.seed6
  · exact A325480Modular.seed7
  · exact A325480Modular.seed8
  · exact A325480Modular.seed9
  · exact A325480Modular.seed10
  · exact A325480Modular.seed11
  · exact A325480Modular.seed12
  · exact A325480Modular.seed13
  · exact A325480Modular.seed14
  · exact A325480Modular.seed15
  · exact A325480Modular.seed16
  · exact A325480Modular.seed17
  · exact A325480Modular.seed18
  · exact A325480Modular.seed19
  · exact A325480Modular.seed20
  · exact A325480Modular.seed21
  · exact A325480Modular.seed22
  · exact A325480Modular.seed23
  · exact A325480Modular.seed24
  · exact A325480Modular.seed25
  · exact A325480Modular.seed26
  · exact A325480Modular.seed27
  · exact A325480Modular.seed28
  · exact A325480Modular.seed29
  · exact A325480Modular.seed30
  · exact A325480Modular.seed31
  · exact A325480Modular.seed32
  · exact A325480Modular.seed33
  · exact A325480Modular.seed34
  · exact A325480Modular.seed35
  · exact A325480Modular.seed36
  · exact A325480Modular.seed37
  · exact A325480Modular.seed38
  · exact A325480Modular.seed39
  · exact A325480Modular.seed40
  · exact A325480Modular.seed41
  · exact A325480Modular.seed42
  · exact A325480Modular.seed43
  · exact A325480Modular.seed44
  · exact A325480Modular.seed45
  · exact A325480Modular.seed46
  · exact A325480Modular.seed47
  · exact A325480Modular.seed48
  · exact A325480Modular.seed49
  · exact A325480Modular.seed50
  · exact A325480Modular.seed51
  · exact A325480Modular.seed52
  · exact A325480Modular.seed53
  · exact A325480Modular.seed54
  · exact A325480Modular.seed55
  · exact A325480Modular.seed56
  · exact A325480Modular.seed57
  · exact A325480Modular.seed58
  · exact A325480Modular.seed59
  · exact A325480Modular.seed60
  · exact A325480Modular.seed61
  · exact A325480Modular.seed62
  · exact A325480Modular.seed63
  · exact A325480Modular.seed64
  · exact A325480Modular.seed65
  · exact A325480Modular.seed66
  · exact A325480Modular.seed67
  · exact A325480Modular.seed68
  · exact A325480Modular.seed69
  · exact A325480Modular.seed70
