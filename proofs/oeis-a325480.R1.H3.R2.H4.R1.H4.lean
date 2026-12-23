import OMAReductions.R_oeis_a325480_R1_H3_R2_H4_R1

/-!
# A325480 at width 39, seeds 45 through 76

The owner of 2 is at 38.  For each seed we place 5 at every allowable
position, then choose which prime to place next separately in each branch.
The certificates below specify pivots and sets of incompatible ranks.

Based on @parton69's modular sieve, @adammcarter's free-order verifier
in PR #227252 and @jlech42's width-39 adaptation in PR #272765.
The certificates were generated afresh. To reduce checking time we
implement the cofactor loop, rank checks and offset loops by primitive
recursion. The step lemmas recover their original defining equations.
A compact encoding of near-full
classes makes it possible to include all 32 search trees in one file.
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
  | _ => 151115727451828646838272

def placed : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,i) :: st => Nat.add (Nat.shiftLeft 1 (Nat.mod i 80)) (placed st)

def slots (st : List (ℕ × ℕ)) (acc : ℕ) : ℕ :=
  Nat.sub (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.add 39 (flo st 38)))
    (Nat.shiftLeft 1 (Nat.mod (Nat.sub (fhi st 38) 38) 80))) (placed st)) acc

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

theorem r39 : ownerRemainder 39 = 23 :: [11,13,5,7,17,19,29,31,37] := by decide


set_option maxHeartbeats 0 in
abbrev top45 : Free.Cover 39 (Cert.seedSt 39 45) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 0 13 0x259210f11c90b78964843d45a021e259210f21c90b7a964843c4b2421e19c17111f8000001f6e27edffb403111f352c908789c484fc4e2427e259210f138909f89c484fc4e2427e441014f138909f9134847c83a429e271213f3138909f89c484fd4b2421e259210f085fc00000042845f4f2cd01888fa8f4c43c20000000ef57d7dffcc0604de445013f52c9087895405fc84242fe4a1013f0857d4b2421e259210f0c00000013b69df4ed201910f908485fc0000001bd763efd1601888f862be24d314f080000001b177fe3efb018127a8e485bc84242fe43d014f51e809f892a4053c48242be10b7860000000d7be9fefed80c09bc217f00000000e557bbdd6406223e10bf90f4053c83a021e241d214f12c90878027e10af842fe1800000015eeffeffba03026f51c90b7842fe10bf800000017e6e6d7b2003111f12c90878904857c45a021e259210f14680b78421e421217f0053c215f352c90878000000036efec5bac03111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 13 18 0x147242de6ad1010f31c90b7908485fcc7242de421217f12c908798e485bc4b2421e00000ffdf9bdf51e380c447cc215f0857c215f51c90b7842be10af9364053c8b2421e44d211f0857c84242fe421217f12c9087842be639216f085bc4b2421e1800000017cffbefbda03223f0857c00000f427447af45c01888f99a108485fd4b2421ea41215f09991808fc98a027ea39216f08000007bbb5fdefef701810f908485fc84242fe441215f12c908798e485bc217f000000aea9d7b87b6406223e10b7a1842de10b78964843d4ba02de1000000756ad7af5ebc03022f226908f842de421217f21090bf842de2ad30000003ebdbf59fd7c0644de641215f000000b23d85fbdc5c06223ea59210f312c908790f4053c4b2421e42d013f21090bf84000000e97bfd6ffda80c093c952029e1087908485fc84242fe421217f0857d47242de641215f13490a78000002776e7a81b1c03111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 18 21 0x19a19a8f4c43cd47242de66a59210f31c90b798e485bcc7242de2a5200003ebee4ffff75fc0604fea4cc8c027e421217f22c9087a964843c85a427e421217f0ce0b888fc300003ffeddff677fb406447ea6cc3c600007b5dfbfff6bbf00c09bc210f0c0000fd33e77ff867d01913798e4c00003fdaf6fa7cb5f019137899c17109f8904857c451908c000000e3e2fcfd5d901892788a539109f9a74453cd3a229e69d114f00000420a8c610360806223e886281211f32090af8a04847cc7242de281211f240908f8400003ffca3ffd47ff80c093d4b2421e259210f140908f840000000468d9b366c80c48bcd02423e00002b5c33bff776880c447c55262de842d010f226808fab44043c300000ff6fdfe9fcdfc0644de441215f21090bf908485fc84242fe10af8964843c4e2427e421217f12090af800003bf7eeb686b8a03111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 21 25 0x686666621217f52c9087a2b4853c8242be621217f31c90b786a45404de421217f31c90b78600035bfcf9fea7f9f80c09bc216f35688a7842fe000587dc32b767fae80c447d0d2429e666a71213f3080006fcfad79fcbf3f01812798e485bd1e202fe459210f21090bf860003efccfa5de77e600c89fc215f12090af98e485bc300000038fddefbf37c0624de6a9114f35488a79aa4453c000599bbd33bcfd0a01888f998421e10878421e28d016f0843c210f12090afa904857c215f08000000ea33fdc77db0189278421e0001edfc9b8fd3eeb80c447d149a629e6a3d310f431c90b7988485fcc7242de639216f22090af90e485bc8b2421e421217f21c90b7a964843c84242fe259210f31c90b7988485fc20000003a55daaed57406243e6a1114f31c90b7800023ce2a8df570b203111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 25 29 0x33352c9087998e485bcc7242de639216f21090bf86007fbffdfbe6ff7ff80c887d4b2421e62d213f0843cc7242de259210f52090af98e485bc005bcffbb34d66fc701888f9986f8e4447e6621217f31c90b7908485fd4b2421e421217f52c9087998e485bc84242fe421217f0857c30000003eb1f59fac7c06443e659210f001fd76efc5e92976c06223e66b01214f3352090afa404853c3000dffcefdef5ff78006447ea25315f31c90b7a104857c84242fe18007efff7eebefdffe03221f22c9087908485fc84242fe18000bfff5effadffd603223f32c908784000001b5f3ff9f6be80c49bccc3a229e00174394bb1b37dad80c447cd14b2421e639216f31c90b7a964843cc7242de421217f31c90b7a104857c20000c182040c08306006045ea59210f31c90b798e485bccc7242de10bf8003fbdf7063b537b203111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 29 33 0xccc37c72223f351c90b79904857c202bf7ed6edd2fdfb5c06049e659210f080005daf3b35ee76bd0189278421e639216f32c9087842be664d211f03b6f6fe6dd7d8b75c06223eb11210f358890879986f8e4447e66a41215f0c07fffeb9d7effdf300191379904857cc8242be180fefbff74fdbeffde03223f31c90b7988485fcc301ffbcfefdeb79fdfc0644de639216f31c90b798e485bccb2421e639216f32c9087842de6c9114f085fc062ec6998726ef25d01888f999999904857cc7242de1807fefff7eeaffdffe03221f42090af860001bfcdf933779ff80c49bc210f0c000000f3f7d7effda01890798b4453c025bdff9d777a7fd701888f999999904857cc7242de621217f32090af9904857c30079fefcfd5e7fbf3c06447e421217f21090bf8600026ebddbecd57fb80c49bcc7242de659210f08000000f377bbfddde01890f801ff1ec6caf1de7be03111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 33 36 0x333330c7ffd5fdbf6faff8000191378710b4441e639216f457c72213f31c90b798e485bd0544407f777faf6efde0000190a79922485bc03285f89c08942fc6019809a640e46ccd3207203227f21090bf9964843c84242fe18000efdb7edfb5ffbe03120f32c908799904453c4b2421e641114f1f96735efc995aff1806223e6901214f30df1c888fcc8242be6639216f31c90b7861ff5fffd9babfffb780c89bcc7242de641215f31c90b79964843cc8242be641215f085bcc7a229e10bf879fbbd872abddeeba03111f333347c909f99999860fbfcffd7b5fbfc0000c89bccc7242de639216f0e2168883c300fafffedde5fffdbc0644de659210f42801e214f32c908798e485bc215f31c88a7860000007dfadf97fef80c49bcc72229e259210f31c88a7800ae33f7e666d7b2403111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 36 40 0x5f2427e2ed37fbfbcfef9ff0000000644de929215f0bff9f4bebe73e9780001813799a1ca2110af99a24a2110af87288444be18ffeffff7cdfbfffde03223f52090af860fff79fdf3def3fbf80c89bc84242fe421217f21090bf908485fd4b2421e259210f04000000d8e7dedfb1f018137a904857fbeefc6c8e617ef71701888f999a404853ccccc7242de421217f083cbbff5bf177febff018137908485fcc8242be659210f32090af8964843c2000000007c7be3df1806243ef47dedfdb89fb7fed00c447cd1f2427e66666687288442be61ca21112f867ffbfff9fafeffff700c88fc84242fe10ff5bdfe36bfd6f7fa03024f31c90b798e485bc84242fe641215f0c0ffd7fdbf5daffb7f019137908485fc84242fe6641215f31c90b7a964843c4b2421e10bf97df9898508be9e5ba03111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 40 42 0x331689599efb3f327d80000003126f2989bffdde7f76ffb8000003226f29890b7845932899448b26500000c487ca6242de531216f30ffff7ffdbb7fdfffe801911fa2ca2110af908485fc2dffecefeadfd9dff7c0604de421217f21c90b78710b4441e186eff7ee54cfefdcba03226f0dd138887c84242fe421217f21090bfa964843d08242bea39216f085bc4b2421e18000000174ffbeffda03223f11c90b7b7dda9e84688f5ecb803111f174908f999994c485bca5242be615bae9b75526eba6c0003024f3321090bf908485fcc9d958c1f665be8c37d996fb0181279104857c84242fea59210f52090af860003797cebfef2f9d80c89bcc8242be19c17111ffd5de17558e39dbfbe03111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 42 46 0x19999c04853ca6242de929215f30effdb9cf9f7b73980001813799853e74e7cc98f9d39f000c093c84242fe1fffeffff2effbfffde03223f449442215f21c90b786683c449ea59210f12c90878904857c3000000067ddffeddec0644dea39216fa5bab5ae19dffbfb4406223e10af9985ab37bead526e0000000c09bca6242de531216f45885a210f3091108888044422200001811f99104857c84242fe421217f52090af9104857c84242fe421217f21090bf842be259210f138909f908485fc48242bfb93d2efd7bada1ee280c447cce6242de88f8e4427e66729215f51c90b79a964843cc7242de421217f51c90b7908485fc4b2421e421217f12c9087ff8fe3ff6e6f7d4f8e03111f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 46 51 0xe5242be529215f08f9595823c2cac13e001812fa2c03510a7990e485bd15f1c884fcd47a621fff7fefb5f98ff7fe000c447ce22229e711210f49490af84b4ff969dfad3ff00000c493ca6242de529215f29890b7a2ca2110afa30f5043e5108857d47242de186ffffe67cefffdce003226f21c90b78a84c5fd47a621eff7d87dd3abf77fe800c447ccea229e669214f0a7f71fb9bd4fee000001890f99cc485bc95f1c884fc2f9fdbf36b5e7f6fce006049e184fdbe7a76e7edf3f003027f116e56313f52c9087a28f4c43d49a629e18000001b7effbcfeb003226f4ffb77676f5dff3f42006223e6531216f329890b79104857c87242dea69214f52090af8421e269214fffbef6fafdcfe9ff7006223e6931216f17c909f994c485bc8e3a08847c23601a00c806c03400006243e61be39111f9aca2110af908485fd165108857d44242fe65288442be439216f0e2168883c84242fea59210f52c90879094c57c4d2429ea25315f52698a786809c443e259210f13490a7d3dfa3ce2a8df5f0b003111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 51 57 0x42de895114f39890b78c44843ce22421e711210f39890b7a4a4857c2777de6eebdddf7a00006049e13e7cf9f366cf9f300003022f19490af87dffbeffdd3fefbc0000c88fcd11f1c884fcccdeaede99b73eef80001888f8421e13f1df9ef4e7e00000003121f39890b787bffe27897bfc4f00000c09bce6242de529215f0bdf67ebe8f77d9fc00018127a4a4857cccffcbfcddaf57fcfc0001888f9cc485bd1f2427e731216f3459442215f459442215f322090af860001f9fcfafe7770000c88fcd2fcffd7ebe57fef20001888f842be711210f43490a7857ecfed6cf99ffac0000c49bca5242be6180ffef7f7ef9ffde0003221f33538909f99efdbf97f7eedacde0003111f0843ce5242be531216f39490af9a964843d4b2421e6add313f0857ffcff5dfbf77bcbd8001888f9c64453cce22421e127f784de709fde000003024f29490af86f8e4447e6b10b4421e11e6cf3471a3cd9e68003021f457c72213f357c72213f159442215f0c3ff7defbe77df7fc001911f8710b4441ea65311f52c9087a77ddf2c52ee7fdf68003111f = true := by decide +kernel
  have h13 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 57 65 0x5f2427e2d92ffb1f5dcfd630000000624de869214f116cc6017f43490a791a4853c8d2429eb11210f343490a7f7d9fbdf1ec7f0000003111f17c909f842be731216f38890879cc485bca5242be511210f447c72213f9f33f7defddff0000006223e109f8427e701214f29890b7999ff1efbff7e6fec000003111f085bce02429e2f9213f29890b794c485bca6242de531216f4889087a444843d222421e711210f49890b79a3a4847ccfefac6e3a75fe000001888f842be6a5114f35288a79cc485bce6242de4b00d4429e136739b394c9ce6000003023f0df1c888fce6242de731216f30c03e9fffb77d7f8000019137999e6cf9aef7aeef1000003111f49490af84ad756ba9595a0000000c487c2adff95bef8b7ff000006049e929215f39890b785effc7dfd8bbff000000c093ccccffcfedeebb75eec00001888f842be71d211f39890b79cc485bc5a26ff5fbeddfbbe0000000c89bce6242de729215f0df1c888fce6242de8510b4421e881211f333cc97d77efddcdb800006223e731114f339890b78710b4441e729215f0c3ff73ffbb77ddf00001911f99a7ddf73ff76efece00003111f = true := by decide +kernel
  have h14 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 65 75 0x2f9213f0857c215f128090a7842be4f9213f0857c215f35fbec3fe9d0000000006223e2f9213f0853c95a027e6531216f28e80a79404853fbeddd9fbd7000000001888f98021e62f9213f3f7bef6fefdc000000006223e731216f17c909f99404853c211f274908f993e484fc5b202fe2e9211f174908fa3e484fcd202429fc77e8f39ba200000000c447c65242be10af8c44843c622421eac92fd3febdefc780000000604de501214f0853ca6242de45253c027e511210f28090a7a3e484fcd202429eb12becfdf9300000000c447ca02429e501214f28090a78b4405bca42021e931216f49890b79cc485bcffaebdfb967700000001888f842be16a8defab549b00000003026f29890b794c485bc210f0bddffde7bb7f8000000181379ef8f5bff7eef00000003111f47c909f85f367cf9d3a7c0000000c08bccffe7fdffbf7780000001888f840820410008100000000c487c23448d1a2448d00000006045e531216f3889087a214043ca02429e51d010f28090a7a4c485bccce22421e8e9211fff9b53f2bd1780000006223e2f9213f38090a79ca4857d1f2427e871213f29890b79404853ca02429e901214f5889087999ef16fbf57e6b20000003111f = true := by decide +kernel
  have h15 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,45),(2,38)] 0 75 77 0x85bcc972027e501214f12889087842de309013f17c909f842de2f9213f6fbbe5ca5c0000000006223e2e9211f18090a78c04853c4a62029e495014f17c909fdcdfe3ff768000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,45),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9)) (Cheap.HC.app (Cheap.HC.of h10) (Cheap.HC.of h11))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h12) (Cheap.HC.of h13)) (Cheap.HC.app (Cheap.HC.of h14) (Cheap.HC.of h15))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,45),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed45 : checkOwnerSeed 39 45 = true :=
  Free.cover_seed r39 (by decide) top45

set_option maxHeartbeats 0 in
abbrev top46 : Free.Cover 39 (Cert.seedSt 39 46) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 0 13 0xa3d216f52698a78600000003d26507acc00c883c30000003df1f7efdf3806445e44d314f0d88f808fc4ba421e275213f12e908789d484fc89a629e44d314f21290bfa914857c84a42fe25d210f12e9087a934c53c315f12290af80000014f2d8334c3003111f22698a78974843d04a62be449013f220809f89114857c30000001dbddff7fbb806049e4a1013f22698a79134c53c215f52290afa934c00000067f5ddfebaa0181278000000ee4d6d8b35c03111f12e90878934c53d48a42be45d011f224809f909485fc84a62be2a3d016f252809f9094c57c49a629e25d210f0c00000007a4ca0f5900191078974843c00000033a4c9df62601888f842fe18af862be245215f085fc8b2023e42d010f0c57c97a029e10bf92b4053c315f0c57c300000001a1468d1a2006045e000000082b1ea9fdd00c447c4ba421e23d216f13690a7a094c57d44a62be441014f005bc88a42be224ad014f21290bf8914857c49a629e18af800000000ac7aa7f7003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 13 17 0xa45215f52a989fa8f485bc3000002fd79f7efd7b806445ea3d216f41298af9134c53d44a62be44d314f21290bf86d094047ea2d010f2128087a914857c3000003c1fc1ff0f78006043e18a7a894c57c4ba421e18000003eb2f59fa87c03221f0c57c00000f84105dde4ba01888fa09b4853c4ba621e25d210f2110000017dedfeffdbf806621e10b7a8d4043c882029e10b7842de425315f41298af84000001bbe9ff6ff3700c087c216f085bc4ba421e18000001e3873e72c7c03024f12698a7842de00000371526787e1c00c447d47a621e666a3d216f22698a79094c57c84a42fe43d216f552809f89748000003f5f7ffa7b7e01813f909485fd44a62be25d210f085bd49a629e275213f12e908789b4853c00000115f63dd0e1401888fa8f485bc4ba421e25d210f11290bfa914857c4ba421e441014f216808790e4053c862027e425217f25a80a792b4053c30000007d68ffed5ef806049e2284a4423e285211f51e90b7842de8b1215f2290af80000028ea472a1d6c03111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 17 20 0xa5d210f357298a7a218f485bc9ca629ea5d210f27298a79094c57d462021e445215f21290bf90c404fc84a42fe421214f21290bf8600003f796befad7df00c093d5ca629e285211f0c000000f4d49f9a93e018127a914857c314f000005d5148e163e5806223e66a3d310f3452698a7a914857d4ba421e625315f21880879144047c84a62be1800007dc9efbb3ef7403024f0c00003bf7e7dfb77ee0191178600001283d26506acc00c883c215f31298af86000000fa7b6d5f91f00c897c4ba421e64d314f085fc0000217156bf5532201888fa042bea5d210f40857cc4a62be10af8684a4443e10af842be10af9894c57cc4a42fe45d210f0857c215f0857cc4a62be18a7a8f485bd44a62be22a000000fafbfffdd5f00cc43c4ba421e10af80000154b05972437003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 20 23 0x353a909fa28f4c43d04da429e625315f133622214f22290af989485fd4ba421ea5d210f31298af860001bbf9f37fbaeff00c093d4f202de180007fbafeddfeeefc03023f218909f9094c57c30000fb7cfdfff4fdf80604dea4d314f12e90879894c57c3000000413009904c8006243e25d210f0c0000000450b162c580189178914857c00019aa4a0cb97c2801888fab94c53d4ea427e86886180000bee5e72fb17c003221f51e90b79894c57d87a821e45215f51e90b79894c57d48a42be63d216f21290bf9094c57cc4a62be44c884027e425315f22290afa914857c300007efdf9f7aedfb806445e425217f21298af9894c57c33622224f31298af909485fd49a629e1a129110fa974843c216f52290afa894c57cd42229e6a1114f0c57c0000145050304002201888fa9d484fd4ea427ea75213f3142908f8a14847d44a62be425315f31290bfa974843d44a62be00b7a93425009fa094c57d4ba02fe431213f21e90b78600007da3e93f68fb400c087c50a423ea25315f52698a7a934c53c4ba421e1800000025e72fb97d403221f34e88a780001354941973b85003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 23 26 0x66826dcac627e863d216f12e9087a18f485bd44a62be625315f0c000ffff7d7fbbffde01911f989485fcc8a42be425315f31e90b7909485fd4ba421ea25315f51298af9094c57cc4a62be63d216f32e90879ac4453cd62229e625315f0004e2a960b2e496e006223e66866a6d214f441e90b7a974843cc4a42fea5d210f51e90b7a094c57d4ba421ea5d210f0c0003fff6f7afd7ede0191378600007ffb7bd7eef6f00c89bc215f32290af9894c57cc9a629e6ad114f085fc000e217156bf55b2201888f9a18421e1087998f485bc210f0843cc7a42de10879894c57c88a42be425217f218909f909485fc210f0843cc4a62be63d216f142908f9aa4453cd52229e10878000e2ea8a47093f2c03111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 26 29 0x333333352e908799998f485bc3003b597c6c3632f8d80644de425315f21290bf860007eee9dbbecdd3b00c89bc8440003fff5f3f9f7ffe0198bf909485fc84a62beae5314f085bd48a42be18000003ae6df3ef97403121f13a909f8974843cc9a629e00271a8afb1ee870a00c447ccd4ba421e661800e9dd4eea75d3b8003221f28290a7a914857d4ba421e625315f31e90b7909485fc316f1298af98f485bcc7a42de445215f32290af822de25315f21290bf9884453c216f31088a786000000b9fb7f7bfcf00c483cc42229e08a7800cb5dc5499c1f87003111f333442908fa199a206000b3283d26507acc00c883cc4a42fe625217f31298af9894c57cc4a42fea5d210f31e90b79094c57cc7a42de625315f52e90879094c57c3000615e4c0bc18579006449e425315f31e90b7989485fc33a32223f51298afaad4453cc4a62be10bf800311300684abcd2403111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 29 32 0x905214f0c06fdfbf7e7cc00000019117ac54843cc37e76223f30c07ffbef767ef7fec001913798f485bcc7a42de645215f31e90b7909485fcc8a42be180030af2605c442bc803224f0c000ffb77f6efd6efe019137909485fcc9a629e6c9114f31298af8974843c04f736f7662e8ff8c01888fac14853ccd4ba421e6a5d210f352290af99a8f485bcc4a42fe1807df33ef09e7ccfbc03223f0c03fefff7d7b7fdffe01910f8601a9a9f209494f90600c897c300bf7efdf9f5efdfb806445ea5d210f21290bf860077fffbfbf8fffef00c88fc84a42fe625315f21290bf9094c57cc9a629e65d210f31e90b79894c57cc4a62be18af9894c57c00798aa796c19a61801888f9999999a8f485bd4ba421e63d216f31290bf989485fd4ba421e18030e1c2860e1c387003022f31e90b798f485bc84a42fe425217f0c0007d996f332df66401812798c484fcc8a42be285211f32e9087842de631213f32290af8025c7a8ea472a1d6c03111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 32 35 0xc1ffffdf3b70000000019137999a414853ccd62a421e66187dfb77efcebf7e00003222f3447e76213f331290bf98f485bcc7a42de84d414f2290af989485fd22a61808afabf0115f57e00c49bd48a42be63d216f21290bf84d47c249e625315f21298afa8f4453c217f013185dc158f54fee806223e6668ed211f3358a90879986eca4443e61c52f11079989485fcc7a42de63d216f32290af9914857d09c938c17feb6f7d69ffadbe0181279914857cc7a42de425217f31298af9894c57cc4a62be639114f085fc04c61770563d53fba01888f999999999999a914857cc7a42dea45215f31e90b786073feefbda6fddffb00c09bc301fdd2f99db3ee97c80644fe425217f21298af86000251d28a8464a3a00c887cc9a629e109f894c57ccba421e18000003ebebbff7f7403120f12e90878115317674993bec5c03111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 35 37 0x18421e6666666666a3d216f31290bf8625f72fb9784bee5f700c887c84a42fe181ffdffefeb3ffbffc03221f0c03fffdf3b5f7fbe760191379094c57c200031ffdfd3e37fff80624de425217f21290bf909485fc215f0c000001d7d5ffbfbbe018907a914453cc7a42de245114f3c0d8fc9f925e46e5006223e666666666666666645215f31e90b7a914857cc7a42de425217f0c03d66507a4ca0f598019107909485fc3003f7efdf9b76fdfb806445e180017dbaecdf6afb7403121f21298af9904453ccba421e641114f12e90878115317674993bec5c03111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 37 40 0xd1fa427e66652d215f33331e90b799998f485bc31b9bffd97137ffb6e80604de425217f21290bf909485fc3000157e9a8fd355fa006049e62420000fffbf3f3f3fff00cc5fc84a42fea25315f52e9087842dea4d314f52698a789d484fc4ba421e26d214fdf538d45798f74385006223e2fd213f0dedfde6e7d3f80000001913799a23f3b109fa4b4857c209004800401200800006243e6872c8c42be6663d216f31290bf84effdfbfbd9fbf7ffb00c09bc23870e1c1840e1c387006045e186fff7feec5feffdd803226f080122448112044891201891790f485bc84a42fe425217f0c00fffdf3b3fdfbe76019137909485fc3000384dc24e13709b806443e425217f32290af909485fc4ba421e64d314f52698a789d484fc315f32290afb78f3154f258334c3003111f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 40 41 0x62dd3dbff79b9f5800000000644de6666668714bc421e111224488122448800003022f35288bbfb4f8872f69f128003026f0fffefffe7d7fbfffdc01911f872c8c44be1fffdfffedaff7fffbc03223f0afdfcddd697efe6eee01813f98f485bc84a42fe18fefbfacdadf7f5bbc03026f21e90b790f485bc84a62be825315f0c0004a9a5452a4953401890f909485fd47a42de10b78974843c300000069514a9a54d006243e24d314f12290afa59cb5dc5099e1f87003111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 41 43 0x18290a79999a3f484fccccca5a77bacdfeb8bdd6780000c89fc8e5b18cffcfcfb747fe7e00001813fa2cb2310afa8f485bc95f9d884fc22a115088845422a10006243e63d216f0a952a54a152a54a952018117a8f485bc23870e1c1850e1c387006045e425217f159646215f52290af90f485bd44a42fea5d210f52e9087a914857c84a42fea25315f57298a798f485bd44a62be180000016e6e92dcf5003120f12e90878934c53c68738aa502cb925b801888f8bf484fccd1fa427e661c52f1107992cb2310af98f485bcd47a42de6111224488122448912003122f31e90b798f485bc222448910244891224006245e425217f0c5f97ddd2b62fbba56019137861ffef3fbdbbde7f7f00c89bc38a5e220f21290bf90f485bd48a42bea5d210f0c000777e7a76ecfdf4018937909485fcdca629ea25315f31e90b788a8000003ef2fffff57c03310f0ce8c888fc315f12698a78fafb1906240bb4b6003111f = true := by decide +kernel
  have h13 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 43 45 0x3348290a7a454843cc3edffeffd59ffdfc0000644de61efdfbe7ebcfbf7ec0003222f51e90b79909485fd47a42de63d216f51e90b7862fbfb55adb7f6abfb00c09bc88a42be425217f52290af909485fc88a42be425217f556e5630002e075703ab01d5806447e63d216f142908f86000000aa627b5cccf00c483d48a42be25d210f757fc5d5148e167e5806223e62fd213f49690af987fedee3eb7bbc0000000c89bc2884442a0151080000006243e66661bf3b111f998460c1810208183060000c48bcd47a42dea3d216f21290bf8584100898208044e1000c097cc7a42de18acfd67e92d59facfc03221f21e90b790f485bc84a62bea25315f0c0000fbf6e7dfbd7ee019117842bea45215f51298af8974843d44a42fe10bfe8b1c42e0ad7eab64403111f = true := by decide +kernel
  have h14 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 45 47 0x1998bf484fca5a42be65153be3a8fec7c753fc0000644de1bf3b111fa8f485bcc3fffbffecfdfeffff4006447e161dda4440eed22387003125f098b162c50b162c58b0018117a2cb2310af909485fd165918857c208044020001008804006243e1c52f11078627bffc31cb7ff863900c89bc3019facfc65e33f59f806443e100204080020408102003022f52e908790f485bcd5c938c53c84a42fea25315f52698a7a934c53c4ba421e1800000025e72fb97d403221f12290afe5bf3354141973f85003111f = true := by decide +kernel
  have h15 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 47 49 0xce0a429e70d114f0aebfbbec5d7f7fd00001893787bf7ef9ebf3efdfb0000c88bd47a42dea3d216f51e90b7863ffef3ebfb7de7f7c00c89bc88a42bea45215f48290a7aabd1f1887a8f485bd147a621e826d214ff57fedd5dc9eb67e4006223e6668fd213f49690af982d4fada935b53eb00000c093c37e76223f51e90b79a10f5043e5918857d0609b8853c222448910244891224006045e425217f429646215f08810204001020408100181178714bc441e18799ecf03c9e67b3c803024f0c07afebc7675fd7bec01813786037efdf3f3e7dfbf600c88bd4ba421e425315f0c0000f7e216fe43dfc018127a934c53c4da429ea25315f15300000079fdff7fbee006629e25d210f0c000000038132cdf8801913fe5bf3354941973f85003111f = true := by decide +kernel
  have h16 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 49 52 0x1c54843cdfa427e68b04dc429e61bf3b111fa8f485bd47a42dea3d216f51e90b7a8f485bd47a42de16dc3b6c0da70edb80003023f0c4382149286042b2400190787b94cae0f72990003136f0c1ffefef7f73ffdfc001910f86fcec447e43d216f52290afa974843d1147a42de8febfc6518b12ef3c000c447ce2a229e8fd213f330bf7bd9e67e77b3d0000181378579af8fbaf35f3f40000c49bc24ec27211b09d84e00006243ea3d216f318a5e210f0b01254010012a00c0001812fa8f485bc262c58b142c58b1628006045ea3d216f0adfeedb75d37fbb6e0018127872c8c44be445215f21e90b7a974843d4ba421e88a3d216f51e9887a3f8ff144b25b73cb4003111f38888a79c44453cc2ff7f9eedfdfe0000000624de1443d092799984fead5f52bbab5f80000c48fcc2b69dd6c1b8da77580006049e83d216f51e90b7a24b2310afa8f485bd48a42be43d216f52e9087a28f4c43d4ba421e10af90880000036fef7ffdee003314f451e9887f8b1d6666ad7eab64003111f = true := by decide +kernel
  have h17 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 52 58 0x731114f39690af9cc4453d25a42be72d215f0df9d888fc37e76223f445364e314fcf7feffcf9bb77c00006223e10879cb4857ce0a429e705214f39690af9cb4857c31bfff7b9f5bfff60000644de181ffdbfefef3ffb00003221f52e9087ff07f3fefedbfbf00003111f16c88b79bf484fc460338bfd5feaf757f80000001890f844891224089122000000c08bcd209b8853c5209b8853c37e76223f0f7efdebf7c7dfbf400019117986fcec447e88defcd7fbcb7eef60000c447c5fa427e715210f0843c2ed7b95f5d8f60000000624de86d214f43a909f9cb4857ce5a42be631d44637fef373eb7de6e0000c89bd48a42be180009cf4eea779380003221f53a909fde35d6fefedf7afc0003111f38a9087994b4857cccd47a42dea3d216f0c7773e3f7e6e7c7f00018137a2ab333188fa974843ffdee31f5f6ffd5f0001888f8c74453cccc37e76223f39690afa8f49cf7ffcb396fffd6000181379a3f3b109f872c8c44be6b14bc421ea3d216f21e90b7863ffef2fbfb7de7f4000c89bc87a42de43d216f22290afa974843d04da429e10b7e5bfb79c54d9e3f90003111f = true := by decide +kernel
  have h18 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 58 66 0x755ba6ab74400000000181279a454843c2ebc7af5cbd7ac0000006045e86d214f23690a79cb4857c8da429e86d214fdf6f6fb8bdbfc0000006223e8fd213f28a908799ffbbd7fefedff0000003111f084fc2fdfa9de9fdf00000000624de10878b34bddedbcd7b7d800000018937a1b4853d0ea427e52d215f0de1d887d4dffd1f2bbc00000181b79de35d7fefedf78000003111f15688a79c14853c2ef6dcefddcda0000000624de915210f49690af9454843d25a42be1bf3b111f8470e1c3830a1c3000000c08bcd11f9d884fd0da429edef8d7fbcb7ee000000c447c215f38a908785775dbf9aebba0000000c49bce2a421e12f3e579e6acfb4000003023f39680bf98af4c07fbfee7d7eff00000191379a1df9e77defeddd2000003111f38290a79a94453ce5a42be72d215f39690afa4b4857c31ff57ffdbdabfe00000644de1bf3b111fab74c4fd5ea621f9efedff9f376ec00000c447c215f35088a7a4b4857d1fa427e905214f38a908784bb655b2ad976ca00000c087d11f9d884fc215f9690af86fcec447e667667b5bfbbb3fec00000c447c215f0ddfff7df3b780000000191379a74453cd3a229e705214f38a9087859b781bc332f03700000c49bc37e76223f49690afa23f3b109f999d99ee6feeecffb400003111f = true := by decide +kernel
  have h19 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,46),(2,38)] 0 66 77 0xc8a5a9804fc017f27e909f802fe2fd213f09bffbfff3700000000018137bfbfe3f6ae0000000003111f18290a78bf484fc5b202fe495014f1288809f842be11162c58a160000000003022f18290a7842be7effc75ae8000000000c447c5fa427e2fd213f09155bba322200000000189378bf484fca62029e521014f17e909fe9b7f77eeec000000003111f17e909f8bf484fca62029e315210f17e909ff6bff6fefec000000003111f476908f8021e139fff7befef000000003024f276908f9414853c5da423e2ed211f39690afa3b4847d22a421e1807acca0f49000000003220ff77ee7e93c2000000006223e915210f111002001040040000000067f3bffd33eb600000000c89bc3fb7dffddfcf00000000604de52d215f47e909f8c54843c017f24a809f9454843d25a42be8fd213f49690af86377efdfbf3600000000c88bd1fa427e915210ff17b8ddd558000000006223e2fd213f28290a7852944047e505214f28880a7a4b4857d20a429e92d215f47e909fa454843c31dbf7efdf9b000000006445e8fd213ffd7ee7e93c3000000006223e10878421e531014f0843c210f3fc7fedfdfd9c00000006223e2fd213f47e909fa3f484fc9fa427e505214f48a90879f9b7f77eeedf00000003111f18290a7a3f484fd112021e45253c027e521013f280808fa4b4857c2a50a952854a900000006045e905214f19690af9bf9ff1d6ba5f80000003111f17e909f8af4abc78d78712f000000018927a23f3b109f924c8300a79414853ce5a42be6183cfbf7efcf3c0000003222f346e989ff7afd7fabed680000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,46),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h10) (Cheap.HC.of h11)) (Cheap.HC.app (Cheap.HC.of h12) (Cheap.HC.app (Cheap.HC.of h13) (Cheap.HC.of h14)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h15) (Cheap.HC.of h16)) (Cheap.HC.app (Cheap.HC.of h17) (Cheap.HC.app (Cheap.HC.of h18) (Cheap.HC.of h19)))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,46),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed46 : checkOwnerSeed 39 46 = true :=
  Free.cover_seed r39 (by decide) top46

set_option maxHeartbeats 0 in
abbrev top47 : Free.Cover 39 (Cert.seedSt 39 47) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 0 16 0xd49242be425315f22698a79154047d44a021e275017f21a909f9094053c89a629e24d314f32090b7a90485bc4e2621e249215f000001ebd9516ff84006223ea3d310f1309087a90485bc86a021e441014f13090879344053c982027e244d314f21298afa90485bc84a62be000000f75a12dafbe00c447c4f2427e279213f153c56213f13090878984843c4f2427ea4d013f224809f8984843c85242fe4a9013f13c909f89e484fc216f52090b789e484fc00000045d4bebcd3801888f8984843cd46a029e425014f25880a79134c53d542027e441216f21490bf9094c57c4c2421e625315f52698a78984843c000000ef75dd8661401888f8934c53c89a629e849215f0043c89a629e009f8934c53c0000006df47fbbf6c01888fa894c57c217f220809f842fe10bfab04043c4e202fe10bf9094c57c33c36223f12698a7842fe261210f085fc0000002ff4a79741401888f862be24d314f126809f862be28d017f13090878934c53d09242be18af80000001aebbf7ecd003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 16 21 0x1a984843c33c36223f0c0000e7eef4ffdd9fc0181279894c57d4c2421e180001f35f8afc53e6803221f0843d4c2421e625315f0c000007efd7bf7cedc01911786786c447e261210f31298af80000fbdfab6f3a89803111f35309087a90485bc9aa027ea31010f56a80878600003ff5f9fedf6be00c89bc210f31298af8629ea25315f123826214f13090879894c57c00007ee774f79664c01888fa984843d4c2421e8a61210f0c00003f6df7ebfe5fc019137842be441216f0857c88242de1800006ddfe6ef7a77803223f0857c215f3085fc00001dc4f5fcbe37401888fa2934c53cd148242de625315f42490af9374053c89a629e625315f53090879894c57cc4a62be261210f0c000001cf71affbb6c01893786786c447e00000594f2f74dd2e00c447d0216f1309087a894c57c216f21298af842dea25315f12490af800001d8febfd7bad803111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 21 25 0x199a1894c57c210f321490bf8421e610879ab4453cc4a62be00063df57aeecff2e00c447cd4c2421e68a61210f31298af86786c447e429217f331298af90a485fc84a429e429217f331298afa984843c4c2421e10bf800063ecbe2b95b6e803111f3344353c909f9a1e484fd10d14c2421ea61210f5309087a894c57d04a62be425315f2309087a984843c5561c805fc30000ffeafdfdddffb006049e425315f21298af9094c57c30000fdbb7d57f176f00644dea49215f52490afa894c57c44a62be261210f52698a7990485bc4c2421e00002005423181f0400c447ccd4e2429e66289211f530908786dc8c049e429217f0c0001468d123428d18019117a894c57c216f344908f80000dcdbabfd73af803111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 25 30 0x66a61210f438626315f2309087990485bc85242fe641216f31298af90a485fcc4a62be64d314f1309087803eeffdde8676fe9803111f33433428490a7a984843c30037fff9fdfd7ffef006447e625315f53090879894c57d4c2421e429217f31298af9894c57cc4a62be10af990485bc216f31288a7990485bc00f9534771fc2d17401888f9990485bd4c2421e629217f31490bf98a485fcc8242de1800fddfdfabfdf77f803024f32090b79094c57d4c2421ea61210f21298af9934c53c315f001fdfc3696aaf7de006223e6271214f331298afa924857cc5242fe449215f5309087910485bcc4a62bea61210f0c000003afb7ef7f77c0189079934c53c217f000f97f9b15f8ffd5006223e66a61210f43353090879184843c89242bea49215f31298af9094853cc4a62be429217f21490bf8984843c4c2421e6b1114f32490af8001667ddeb8b0fc3803111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 30 34 0xccccccc8242de4b18c4421e183dffe58eeb7fcb9d003226f31490bf990485bc203870e183860e1c38006045e641216f0e3188883cc4a62be429217f530908786d074249e625315f0857cc9242be6d1114f32698a798e4453c1bf6570dc1be3c56801888f99998607bf9fd7fb6fbf00000c89bd49242be629217f32490af9924857c85242fe625315f31298af9894c57c3000000b9fdf77bfde006241e641216f21a88a7815f4ffd6e3bf7f06803111f330e11c8893cccc5242fe641216f32490af90a485fcc9242be649215f31490bf990485bcc9242be661210f1309087842fe631114f00bbcff93d1bcb7dc006223e66666a61210f52490af860147fb76f28bf6ede00c89bc85242fe45084c429e89006c427ea61210f0843d4c2421e64d314f31490bf8600000177f9fafffbe00c483cc5a229e18af8078afbdeebca2ece003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 34 39 0x240484fd212429e666649215f0e3188883c85242fe429217f21490bf990485bd4c2421e661210f21298af9984843cdc2229e64d314f32488a78984843cc4a62be649114f0800000024e1d3a74e0018917862befd79bff7b8d21b81800c447ccccccc8242de629217f32490af90a485fc30003c78b1c3c68f1e006245e689211f32288a7a914453cfaff36edf47fbbf6c01888f9999999863efdbbf7eb5fbf00000c88bcc31ff7fffbfd3dfffef006447e849215f21490bf90a485fc84a62be641216f32090b79894c57cdb2229e641216f32088a78984843cc5242fe2c95bf77fa53cba0e00c447d202427e6666661bc2b110f99990485bcc9242be8718c4421e641216f33090879954847cdaa229e649215f31298af83790fd5aeabf7ecd803111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 39 42 0x11e2423e709214f33329890af994c4857cc8242dea41216f0b709b84c426e13709801890f88bc3b19400880c200110185003217fe2fe3ad7c5fcf500626de441216f21298afa90485bc216f51298af8924857fb0fc7ec7b5febdd6c01888f999a404a2009120481000000001891f9cc4857c3807a223f44807a213f52090b7985e41a9a9720d4d4f9000c097c85242fe1c631110790a485fc89242be441216f22090b79094c57d4c2421e261210f32698a7990485bcc8242de2a707c621e249215f74fdcdebd1516ff84006223e66b19210f3330be7b27ce6479ec9f0001812785bdfffdf773fffbfee00c09bcc8242de441216f22090b790a485fcc9242bea61210f0c03e9df4ee277d3be801910fa984843c84a62bea41216f21298af9fa75efbdd484b6bef803111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 42 45 0x333333352090b7990485bc89242be429217f21490bf8600066506a8ca0f59800c883c210f51298afa934c53d44a62be2a7c7c621e261210f1309087fe79afdcae9ef2ec9803111f180909f8bc4847d232421e919210f0a51d20e8474a3a400001890f9877efdebf76bdfbf40000c88bd48242dea41216f0a51d28e8474a3a51d001890f87fffaffb67bf5ff6fe00c89bc88242de429217f22090b786000ffb7779bbdedde00c88fd44a62bea61210f3085ff3aff1dc4f5fcbeb7401888f842be66909214f48c90878421e901213f330902040800204080000018117859bfdbe3333fbfc00000c49bccd48242de429217f32090b7990485bc2c38896ea1844b770e00624be449215f22090b790a485fc85242fea25315f52490af9094c57d4c2421e261210f0c000000ef57bf7efdc019117a055eb7944afd13eb803111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 45 50 0xcce6242be879213f29890afa90485bcce12429e6a4d314ff4f7dfebbd7f6ffdc006223e66719210f338c90879a2403d109f9a2c03d109f848102040010204081000c08bd47a5ffbdffe3fb7bfff7c00c09bc2f7bbbef375deeefbc006049e429217f352490af90a485fce12429e429217f445309087a042ff3cdd8fa2f8ae5edb800c447cce12429e531215f330850c2860430a18500001890f999ac6311087a90485bc33dbee5f9f97dcbfff00604de429217f0c00034685123428d18019117a894c57c216f0c000001e3f6f1ff70c01911fdf7f8dccbabfd7baf803111f180909f9999a1c4853cccd26242be4b00f4427e8669214f984a215f0c6ffb4fead5f69fdd8019137a924857d4c2421e18002bf3578afc57e6803221f0843d4c2421ea25315f0c000007ebd7bf7eedc01911786786c447e261210f1309087d269cfbd7ab6f3e89803111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 50 59 0x19cc4857c27f7fcfebfdfdff800006049e15fdfebf9fe7f7fc00003024f0e01e888fc3807a223f53090878aa4c43ffbfe7f8fe5ffbc00001888f9cc4453ce6242be931215f0cbffdbfeff57ffb00001910f991c4853d1ea621ffdff9ff7dafd5f80000c447c2bcfde7eb3d7800000006243e14c7dd98dba31f0000003024f39890afa2cc2510af99b64453c9242be6a71214f53c909fff7debfdde9ff5b00003111f218d06117f38490a7a4c4857cd252429eb309442be15fff19fde27ffc680003024f0e3188883ce12429e8900f4427ea55313f53890a7df7eedbdeebfa6f80003111f349890af99124857d48242de901213f4fefdddfbfd3deff80006223e666731215f0ffddf7aeff777fe00001911f99ac03d109f9a463110879a403d109f910485bd49242bea41216f344defe56d1fc7fab7c0006223e6719210f352090b7a90485bd48242de449215f5309087a924857d14aa627ffdf7bee6dafdd7f8000c447ce12429e17e5bf6ddb6fc00000003121f318472214f52090b7a14c2510af85a775b466b29dd6d2000c093d49242be441216f5309087a984843c3000000bbb5ffbff5000644dff5ffbf7372bf9ffa000c447ce12429e6709214f3349890af99cc4857d1201e884fc242850a102850a1400006245e6449215f52090b7a90485bd48242de261210f52a989fbb2967edfeb8f7fe8003111f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 59 75 0x49890af8427e509214f3def7dffbfd0000000006223e301213f178908f9274053ca02427e2cd016f1196de017f480909f9f777ebecbea000000003111f16e9fb59fdecfef000000003223f29890af8427e509214f28490a79274053c5aa02fe51d014f48c90878c24853c200810200080000000006045fece9baf7b8c00000000c447d202427e4ad013f328490a7a40484fd212429ff5feb7f6fae00000000c447c602427e610878421e1087a4c4857c301eb3283d46000000006441e779bfbef7ead00000000c447ccdd248447c602427e2f1211f48c9087a464843ca32421e719210f1174ba27f3fd2f979fc0000000604fe919210f3ce3fd7fb3d7e00000006223e719210f0992264c893264000000181179464843cffaef7feff5fc0000001888f8429e10a79a1c4853ca6242beb19210f0cfd7bf7efd5be00000019117f66faffcfebfc0000003111f241f6e7fbfbfdfc00000006427e719210f0b468d1a2460d10000001811784bfde57f7caff8000000c093ca6242be67fddb9ff7baef8000000c447ce32421e6731215f33084fcffbdf7deff5e58000001888f9c64843cd232421e6931215f333debbdfbbfd3fe0000006223e6531215f49890af8700f4447e67fdfb9ff7fadfd000000c447ce12429e531215f080200080020408000001811798621ffdfdbff7fa7fd800000c447ce32421e531215f0e3188883d0a11c8853cd3fbf97feff5bfb800001888f9c0484fce6242be731215f0becca7d8967b32c000018127a2c63110879fb7f4ffdfebff7800003111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,47),(2,38)] 0 75 77 0x857c2729f94f8a40000000006043e210af842bef5ffbff770000000000c447c612429e919210f25a80a78021e301213f46480b79f7b67fdfe8000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,47),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))) (Cheap.HC.app (Cheap.HC.of h10) (Cheap.HC.app (Cheap.HC.of h11) (Cheap.HC.of h12))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,47),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed47 : checkOwnerSeed 39 47 = true :=
  Free.cover_seed r39 (by decide) top47

set_option maxHeartbeats 0 in
abbrev top48 : Free.Cover 39 (Cert.seedSt 39 48) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 0 18 0x28f4c43d4ca421e1000003fafe7fdfe7f003024f085bc216f0d1968887d4aa627e10bf800000001040024040032000007f55c3ddb6b2006243e255313f51e9887a994843d096a029e1a32d110fa8f4c43c310f000000004018000020064000007ef598f3f87800c487c310f3130043c310f000000000000000100064000003ef79ef9fe5c00c487d4aa627ea3d310f532908789f484fc8aa627e455313f51e988789f484fc0000000004428011001900000038ee57abec9003121f13290878994843c892029e2439013f121690bf9867c74447e265210f1329087840000002fbba76ffd400c09bc4ca421e000000cf79e53eb5000c447d4aa627ea45216f526809f8021e0000000102004008000c8000000d570ff7fed801890fa8f4c43c217f528809f9134c53c217f11556809f842feaa1013f085fc4aa627e289310f13e909fa8f4c43c0000005ed34e25e6001888fa994843d47a621e445013f13c80bf9154c4fd0489a629eaa1013f0c43c0000000000200000001900000003ee68c9fde003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 18 23 0x43331690bf88f4c43d4ca421ea3d310f146908f8621e27d213f52a989f80000040002100000003200009f57dc3dd9f96006243e86189f9a91485bd47a621e180003f79feefbf7df003024f56e989fa994843d4ca421e42d217f51e9887a994843c313f000040000100200400064000025efc997a5f1800c487d4ca421ea3d310f51e9887a994843c3465a221f52690af8421ea3d310f5329087a91485bd47a621e0000000040080800000c80000efd713ef05eb801890fa21842bea65210f327298a79842be10af8994843c314f0000180200000880800640000036b68ffae16400c487ccd48a42de4e1014f5329087ab74043d0300000ff6f9ffdf5fe006049ea3d310f51e9887a91485bc3465a221f5329087a954c4fc00000200010001000019000003abfa1bce48b003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 23 29 0x19a994843d4ca421ea65210f53290878421e10af8000a0004080100200032003ea7f27c3f4fbbe006243e666a65210f21690bf991485bd47a621e0002804012004008000c80038f55fd3f677ed801890fa9f484fd4fa427ea7d213f5329087a994843c3000ffee7ddefddcfa00644de44d215f52290b79ad4453cd6a229e84d215f000200000001100000064001b75efd9dd1be7800c487d4ea429e6a45216f0843c85a42fe10878421e10878421e6b1114f13a90a78001002000000000000320005b3b7fcf5cbf3c006243e66a65210f53a90a798b485fc2684a023f21690bf8a34847d5ba627e64d314f000240600980a0140006400027a0ee87aa9d7800c487ccd48a42de6a65210f352290b7860001ffef7b7ff3ffc00c887c300017ef7ad7bdbbde006447e42d217f55880bf86d074049e18000ffb2fedb7dedb003023f5329087860002fdef7af7377bc00c88fc85a42fea65210f0857d4ca421e18000003afcfff5fb7003120f51e9887a954c4fc000500802604c01800190000182b920140d82003121f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 29 34 0xc34853ccc3827e223f42690afa934857cdca829e4d215f081fe3efdc75bf8fbf8018127a91485bc85a42fe183162c58b062c58b1003222f21690bfa994843c85a42fe69d316f5329087a134857d14aa627e10bf82fcded39c66cd6dd003111f0c03f7efdfb74000000019117999998607fd7feffb6ffa00000c887cccc8a42de645216f5329087a994843d49a42be8a3d310f32290b7842de1800000f9fef9fbfdf003120f014e3d757cf755cbe006223e6666666661c11d111f9934857c301bf9fd76c7b3faec00644de42d217f52290b7860006e9e8d9371ba7c00c093c210f5329087a042bea45216f31c909fa8f4c43c0286cfdeb3ce0ecb801888f9998601fdfdeffb7bfbf8000c887d4ca421ea65210f48698afa994843d085a42fe8645216f32a989f8073df7afa76e7fd6003111f3352290b7a434853cd21a62be90d315f31690bfa994843d4ca421ea65210f48698afa994843d4ca421e8a65210f31488a7842de1887803fcea3ac6e2ea5f003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 34 39 0x90d214f333332690afa934857d48a42dea45216f32690afa23eef9bfaae1feffdf003111f3348e9087999a2413f109fa934857cc8a42dea4d215f52290b790b485fc30efdfbf7ed5fbf7ee006445e42d217f21690bfa291485bd48a42dea45216f51e9887868cb4443e645114f13e909fa8f4c43d47a621e50f775ef68a712f3000c447ccccccc9a42be645216f32690af861ffbcfeffb379fdfc00c89bcc8a42de889415f32908790b485fd052262dea65210f53290878621e831ef7fcfb92327f7800c447d121b98c53cccd1209f884fcccc8a42de62d217f083ff5bbdbf76b77f78018137991485bc30f6dffb6fcdb7feda006447e86f4b4423e64d215f32290b7a994843d0caa627e10bf82fd0fea6e4eafbdd003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 39 43 0xe1a429e66666a4d215f52690af843d93e7a238f64f9ec00c093c85a42fea45216f52290b786001dffefbb7fbbffc00c887d114aa627e810bfeabfdbfaae1eedbd9003111f33348690a79999985afbdd7cb5b7bafb6800c49bc357deebe5acbdd7db400624dea4d215f0c1ff79fdfb7af3fbf801913790b485fd052262de1a32d110fa8f4c43d0310f4c4e5bff7acc79fc3c006223e691d210f33333352690af985b7bbf66f6b77ecfec00c49bcc85a42fe6a45216f52698a7a994843d303beafded3df3fcb801888f99a41484fcccccc38e66220f3353295ab3fb00b467f6000003126f30dfbf7eddfa77efdf800191178ac7331087a91485bcc9a42bea45216f32690afa91485bd114ca421ea3d310f451690bfa1a2f4338ec57abed9003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 43 46 0xcd1209f884fcd49a42bea45216f52290b7a91485bc85a42fe1b4f7ff73686ffee7d003226f5329087a934857c210f5329087a0a34847d48a42dea3d310ffdf3bbf4c4fbc1fae006223e6905213f3330b71ee6e1dc5c7b80000181279844025200290094800000c48fcd49a42be6a4d215f52290b78551ca8e4462a3951c800c487cc85a42fe688a65210f53290878994843d149a629efabe436a68ffae96400c447cccc210f482909f9999843ffd5f2c7bfabe00000c49bccd48a42dea45216f52290b7a91485bc38e66220f5329087a434c57cd3a62de42d217f0c0003efdeb77ef5fb8019117a954c4fd4aa627ea45216f51e9887e0d71ab39a7b6af93003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 46 52 0x91d210f3334088a7a2413f109fa934857d48a42de44d215f52690af860ffffd4fbbdffb9e000c89bc89a42bea65210f52a989fb4ffdd5bf677cffd8003111f333309fb67db5ed3f6c000001890f84f9b74dae69f36e00000c487d48a42dea4d215f0e3998883cc4ea429ea55313fd9edbb97fcffdff38006223e666666153fe9ff0fea7fd000003121f352690afa91485bd49a42bea2d217f0fffbfff9fd7effff7001911f871ccc441ea45216f0c7bf7ef9fb67efdfb001911790b485fd1051a423eadd313f447d5d3d07743d5cebc006223e666666a4d215f351690bf9114cf4f7e5c9e1efcbb38018137a934857c85a42fe70d315f557a3e310f52690af8621e27d213f52a989ffabf4fa9ee1eedfcb003111f33330b8f3c79c3c71e7800001890fa2c73310879a934857cd48a42dea45216f08d5c6ae1571ab8d5c001810f861ffbcfebfbb79fdfc00c89bd49a42bea65210f4532908790b485fd147a621ea65210f12a989ffe5dc97af265e9fc6003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 52 66 0x427e6687d213f3edefbff7bcffc0000006223e905213f358e90879a0f7fbbbfbfebff0000003017f0a2a3808fce3a421e69ebef6ee7f9ff8000000c447d23a421e91d210f0a14285081428500000018117a2c33b10a799febdcffbfe7fe8000003111f48690a7999fefedffbfe7fec000003111f48e908784befd57cfeafbf800000c093cc30efcfbf7eddfbc000006445e7fbfd7feff9bfb800000c447cccc30ffd67f7fddbce00000644de665210f3fdff3ff7fcdbde000006223e8f5211f09deeef757b3800000001890f9a2413f109f84fffa5dedfbf5ba00000c09bcd4ca421fabfe7fedf9ffbe00000c447cc281020400102040000006045e6a7d213ffdff9ff7fcffdf800006223e17e77f3bb9cfc00000003121f330fe7bebfdfc77ffc0000191379134857d4ca421ea4d215f4fdeeaff7fcff57c00006223e668904fc427e1afff7bfbfe5ffef00003221f53e909ffeffdbfbde7feff00003111f348e9087a474843cc2f777bae6f5dddef00006049ea45216f52290b7860ffdf7effb5ffbe0000c887d2b7feebdfd3bf7fc0001888f9bd4847cccd49a42bea45216f52290b79ac7331087871ccc441ea45216f47a9887abd4c43d1375fef59de3f577a0001888f9999a2413f109f985bbbf6d6b737efac0000c49bd48a42de11a775b4aea69dd6c0003024f4453e909f842be93b7f4deef9ff8f70000c447ce1a429e66616bfddd3bbaaff7750003024f3889b7bffd33ee7ffa670003226f4146908fa7ef79fbbfa7feefd0003111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,48),(2,38)] 0 66 77 0x729ec443e319dc223e64ad014f148e9087defedffbfe0000000003111f327a908fa3d4847cf77feffdfd2000000001888f89396d1e4d320723e6000000003227f28690a79434853ca1a429e50d214f1689b3bffb9b766000000003026fedf9bef7fcc000000006223e661bbd5ffeafe7000000003223ff5ffbff7fce000000006223e610878421e90d214f0c2ff79fdff74000000019137fcffcffbfe6800000003111f482909f99fefddffbfe7c00000003111f482909f9284053ca1a429e71d210f3fcffb7f7f4fc00000006223e905213f46e9ff3fdd79b6fb00000003027f3fd7fbff7fcfe00000006223e10a79991d4853f76feffdff3fc0000001888fa434853cc2dbddf7b7b5fb8000000604de91d210f0c1f779fdff7ae00000019137feefdffbde77c0000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,48),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,48),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed48 : checkOwnerSeed 39 48 = true :=
  Free.cover_seed r39 (by decide) top48

set_option maxHeartbeats 0 in
abbrev top49 : Free.Cover 39 (Cert.seedSt 39 49) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,49),(2,38)] 0 0 18 0xa4d314f51e98878ad4c5fd4b2027e45d211f266809fa934c53c86242fe818a7a042fe0000000000000400000c800001d97e572f69d001890fa954c4fd4aa627eab1013f12490b7a8f4c43c0000040020040080001900000163faff5eeb6003121f3140909fa934c53c310f13490878621ea55313f1349087800000200000000800032000000ad7ddfbf62c006243ea49216f1349087a934c53d47a621e269210f52a989fa8c4043c89a629eaa9013f08000003af74fdef970018127800000000002000000032000000c1b5bbaff5c006243e251215f22080a789a4843c972029e008789a4843c25892026f0c000001bf76fdfbb3001911786807c447e269210f0000006fddb79f44c006223e1a42f110f842fea3d310f52a989fa9a4843c217f085fc972029e2a847c621e269210f085bd49242de10bf80000000100000000003200000005d4bebcd70006243e279214f51e988792c404fc89a629ea55313f085fc00000020060240000019000000027e3f96fb8003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,49),(2,38)] 0 18 24 0x1502427e891211f52490b79862fe008f8a44847d49242de43d213f45349087a934c53c522423e649216f35488a7a8f4c43c0000000040080000001900009bd7b6a2ddf08003121f3452490b78a84c5fd4d2421ea3d310f56a80b7ab8404fc86242fe269210f5349087842bea4d314f1349087992485bc0000810020040080001900002b86e0ff1e2b4003121f332490b7ab74c4fd5ba627eadd313f534908790f4c43c30000002bfc077ec0c006049e189f80000000980000004003200005fe6c57e3ef54006243e62a5316f5349087a042bea4d314f00000008810820100006400007dcef9ef2ec9800c487d49242dea69210f53490878a5405fd4d2421e6ae5314f0c53d14aa627e0000000000000028000c800005fbdb776fa0e001890fa934c53c51a62deae1010f22698a7802de269210f5349087a8f4c43d4aa627ea3d310f085bc00000000000280400019000006f7bef28ba38003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,49),(2,38)] 0 24 30 0x330c01eddfbf76f9f8000019117a434c57cc6242fea69210f32890af90c485fcc6242fe8ac1114f32698a7a954c4fccca623e00f4ffd6f3bd7f06800c447cccd0f2429e1801ddbf7eedfbf000003222f35349087860077efdfbb6efdfb800c88bc85a429e84f47c621e431217f32490b7a92485bd4d2421e6bd114f31890bf9af4453c00002004008000000019000599f77ee283f0e003121f43490879a9a4843d1ea621ea49216f5349087862fe1a01f111fa92485bd47a621e610bf800000010001002000032001f1dc4f5fcbeb74006243e666a49216f52490b79144857c016f40843cc9a629e0000000400000002000c8003cdbb7d1fe6fdb001890f9a9a4843d4d2421ea69210f21890bfa18f4c43cd62229e0000000000901002000c8001dffbbf0ce9fd3001890f99a9e4853cd4d2421ea49216f53c90a7a9a4843d4a242bea49216f08000fefbf47ffdf7f001813fa944857d0a242be1a01f111f90c485fd147a621ea49216f52890af88f4c43c50a621ea55313f0c5bc0000020000080104001900000b276c3e1b090003121f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,49),(2,38)] 0 30 35 0x321210f330c37afdfbf767d00000019117861ffef7cefbbfec00000c89bcccc9242de631217f22890af992485bc86242fe649216f421890bf86000acfd67ab3d59f800c887ccfa62fea51215f440c43c2abdbdaeb16e07cf001888f999999a9a4843cd4d2421e451215f21890bfa192485bd033c2e224f09a0e8493d47a621e63d310f0c43cc6242fe0256fddff94f2e83800c447ccccd212427e66a69210f5349087a9a4843c3843e223f5349087a9a4843d4d2421ea69210f431e909f862fea69210f0857cc7a427e10b7a18d4453c03e54d1dc7d8b45d001888f999a9a4843ccd4d2421ea69210f21890bf9a94c5bd0216f401fc6e6dddfabdd7c006223e666911214f48698af992485bd4d2421ea69210f48698afa9a4843c3004f50c9e8113d430006449e42d214f451e988798057bef75e12dafbe003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,49),(2,38)] 0 35 41 0x242484fccccccc8e21e8853ccd49242dea51215f52490b790c485fd47a621e8a55313f1349087ede43f56baefdfb36003111f3335909087998720d4441e6a49216f32490b7a92485bc86242fea69210f52490b786807c447e431217f53490879944453de6fd6d8de77a37df001888f9999999944857d49242de1bffde7e7fe7bcfefc003226f31890bf86fbf7efdbb97efdfb800c88bd49242de22fd044f7f7ff9fe9efff7f800c09bd49242de431217f334908786785c449ea69210f37088a79924453c4f2429ef5ee788ba97d79af000c447c622429e68f9211f3331890bf992485bd4a242be451215f432490b7a29a4843d4aa627e10bfa954c4fcebbcff93f1fcb7dc001888f99a20484fcccccc9242de649216f32490b790c485fd4d2421e6a69210f1349087a09ee3df57acedff2e003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,49),(2,38)] 0 41 46 0x6666666a49216f52490b790c485fc86242fe6a5316f45349087a9a4843d1147a621ea4d314ff3cd7ee67cf79764c006223e6921210f333345906a210f352490b7a92485bc86242fea49216f40c5fd49242de8dd313f52490b7a2209a4843f656dd7bdf776198d001888f99a42484fcccccd4a242bea51215f21890bf90c485fd21a62bea51215f40843d14d2421ea3d310f51e98878954c4fd34f15f7bcf7945d9c001888f9a42484fcce42421e6136eda6d5a4dbb6000003024f3438482213f0ff7efddbf76fdfbf0001911785cfa7f7cf9b4fefdf000c49bc2fdcfdfa9d9f73f7ec006049e431217f22890af90c485fd4d2421e431217f4457298a7a042fef3763ecbb2b97b6e800c447cd222429e666666649216f52490b785a07d03c81b40fa07800c487c86242fe90d315f0c007dd33a37faa6740019137992485bd03485e221f51e9887d87e3f63f2ff5eeb6003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,49),(2,38)] 0 46 52 0x33352490b7a92485bc8a242be8a69210f34faff7eaff4ffbbf60006223e666a31217f45906a210f52490b790c485fd4d2421e431217f4451e988789a4843d3efddff3bf0cedfd2001888f999c34453ccce19d8453c2cfde3ee3f59fbc000006243ea49216f352890afa92485bc86242fe451215f52490b7a92485bd4d2421ea69210f5349087860000004ff10bfea1000c093d49242dea55313f412890afe9fb9bd3b6a2dff08003111f33333352490b7855b4eeb41d96d3bac000c093c34fff7dca9dfefb9d000644dea31217f52490b78454a952854a952a54800c08bc2870e1c2870e1c3870006045e431217f48698af90c485fc4d2421e2d530000f6ebfdffeddfc00644dea69210f0857d149a629e269210f52490b7fdfb2b84e0ff1e2b4003111f3090528290142000000001890f985ff94bfd2b3fe5400000c493ccc9242dea51215f51890bfa944857c3fffbcfedf5f79fdfc00644dea49216f21890bfa9a4843d4d2421e1800001f6e63befe9c003126f52a989fa75ff2ff262bf1ffaa003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,49),(2,38)] 0 52 67 0x1222429e66881213ff3df7fe7fdff80000006223e909213f324887a214f3dbef7feffdff80000006223e911214f30bf7cffebdf7df8000001812786f924443e869210ffbf77faffdefa0000006223e6879214f3440909ffdbdbff7feffd8000003111f35688a79988bf4117dfcffe7fafbfc000003026f540909fbdfebff7faffdc000003111f38890a785cbd4b95ad32f0000000c093ccfefb9ffbff7fef000001888f9a20484fd222429e7f7beffdffbfb7c00000c447cd42229e6157669ae6d25dc0000003124f34f3df3feffdffbf000006223e668b20d4421ea51215f540909fa7dfdaff7fedfdf800003111f33448482213f0bfffdaebff7fbdd0000181379ac83510879ac835108785fb7e5f4fcbedf980000c093cd1ea621ff7fad68ffbff5f80000c447ce22429e666851215f09ce82c70173a0b980001811fa92485bd4d2421ff7f8cfdbbbff7fc0000c447ce12427e6a51215f52490b7a92485bd49242dea69210f484909fa9a4843d5ea621e9f7fef3ddf94b6fe0000c447ce22429e6890904427ea49216f52490b7a944857d15ca629e8a55313ffaff7def7ddfbf100006223e6921210f333330e120888fc2551aa8c544aa35000006243e451215f5349087a92485bd149a629fb2967ddffb8f7fe8000c447ce22429e8f9211f330b1bb8dd86e6377000001890f8720d4441ea49216f52490b7a92485bd47a5eeefaadbd9df57f4000c09bd4a242be17dcfdfb1faf73f7e0003024f52490b7a19d7faea27aff5ffb0003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,49),(2,38)] 0 67 77 0x19c779088f99c779088fa444853ce0a59fdebecf3b000000000c09bc3dbefdbe7f5800000000604de4ad013f48890a794c4053ca22429e511214f28890a7a484843d242421e97fe9e8beb000000000c447c2ebcffb6ff5800000000604de909213f4488087f5ff9ff7fee000000003111f330843c210f484909ff9ffbfc7f6f000000003111f28890a7a42484fde288447cce3bc8447cce3bc8447c214f30853fedfdffbff7f00000001888fa42484fce42421e521210f59090878bb4bfefebe9ff7fc0000001813fa24241109ffddfafb2feff80000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,49),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,49),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed49 : checkOwnerSeed 39 49 = true :=
  Free.cover_seed r39 (by decide) top49

set_option maxHeartbeats 0 in
abbrev top50 : Free.Cover 39 (Cert.seedSt 39 50) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 0 19 0x35369087a934c53d47a621ea6d210f51e9887a8d405fc89a629e00b79134c53d59a021e1800002c6fe637fa18003223f085fc000021102000100800190000008cb07abde64003121f52690b7a8f4c43d562027e26d210f51e9887800000040200400200032000007c7f1ff3f698006243ea3d310f005fc8aa42be0087842be24d216f5369087800000010003000000032000003ddb9f93ee38006243e6188799124053c016f25e80a7ab14043c310f52a989f8a1484fc00000000801000800019000000aeec75abe1c003121f40d090888fd47a621eacd017f51a8087930404fc4da421eab5013f1369087a934c53d4aa627e0000000000800002000c80000032ee4e9ff90001890f842fea4d216f1369087842fe6a51013f1369087910404fcd54a027e10bf842fe26d210f12a90af868484447e0000001af19ee6d1000c447d47a621ea59013f22698a790d4053c014f25e80a792c4053c952029ea3d310f13e90a78aa11f188789b4843c000000084000000000190000000eb4e9b4e68003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 19 25 0x6295211f14a908faad405fd4da421e295211f0c000fff6ff2fbdede0019137a9bd1f18878a54847c216f51e9887a09f4853c0000100100000400001900017def54be39538003121f0c43cccd49a42de8a6d210f52690b7a9b4843d46a02fea6d210f0c5fc216f30c0000033773df6ef600189078000010000040100000320000b441f8f779ad8006243e6a3d310f5369087a93485bd4da421ea3d310f570809f90d485fc300001f5fcd6e3cbf800644de2294c4423e0000fea6d3eefbdf000c447c017f5728087802fea3d310f430c43c00004000000020000019000037effced9b75c003121f351e9887a9b4843d4da421ea3d310f5369087a93485bc98a029ea3d310f085bcc9a629e0000008809010020000c80000e82ae4f5ecbc001890f8629e10b78600000fbe63df336f000c88fc54d8f8c43c8a2029e10b7842de285316f0843c216f12a90af842be285316f085bc00000010020400000019000005edd4b51a53c003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 25 30 0x6a7d214f33348698afa9b4843c8aa42be1803fef6ffcef7fbdc003024f32690b7a434c57d4aa42bea6d210f40857cd82229e6c1114f0c00001709b049c22e001910f9b04453d0019b3f7ac6e1ea1c001888f9a1b4843d50a427e6a4d216f35369087a93485bd4da421e635017f0df988887d4da421e435217f0c5bc4da421e0008010420000002000c800a1d85783ddedba001890f8421e18879998d485fc210f0843d49a42de255215f0843d49a42de10b7a8f4c43c310f0000000000080000000640035eebbe1ae7757000c487d4da421e66a6d210f21a90bf9ad4453c00040000100204400019000177effcef2f778003121f536908799aa1484fd4da421eaae49c629ea55215f4369087a9b4843d4da421ea6d210f52690b7a9b4843d4da421ea55215f52a90afa9b4843d49a42deae5314f55888a789b4843c0005182214220850001900021001300b94950003121f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 30 35 0x59a60eb3283d62000000000c883cccc30ffaffdffcdff4000006443e6187dfffe7fee7fffbc003223f5369087a9b4843d4da421e435217f52a90afa9b4843d0215f52a90afa218f4453c0bdbbf3ae669f9aa001888f98b74c16c7eb6bf5b5c000001911f999a9b4843d49a42de6a6d210f332690b7a9b4843cc6a42fea6d210f32690b7860b7effbff2ddffff000c09bd0210f4085bd47a621e86d1114f0778914369ef3d8d8006223e6666664d216f5369087a93485bd4da421ea4d216f08073f7e67e7dcfdfa00181279154857d55b958c4fc4aa42be180003c04cc78291ac003120f51e98878a14c5bcc9a629e810bf81ad7ee0bcf39f344003111f35369087ac54853d49a42dea6d210f52690b7a9b4843d4da421e90d315f40857d10c9a629e01dddfbf33b4fdda000c447ccd4fa429ea6d210f32690b7a434c57d4da421e64d216f48698af84019e7cb3e39b3cf9000c087cc9a42de1801f6debf8fe9bd7c003126f51e9887806f79c574bebff7c003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 35 40 0x4929087999a2c9371087985bae9b71d32eba6c0000c093c3fbf7efcfb97efdfb8006445e17ffddfedfcfbbffbc003026f52690b7a93485bc3926e220f21a90bf90d485fd49a42de26d210f32698a7a1934c53fcf59ef2ee4e9ff98001888f9a3f4847ccc9a42de6a4d216f31a90bfa93485bc25dfbdfd7b8f7bfef000604de855215f536908799bf31108f860072fb97d8bee5f7000c887d4da421e18b7a8f4c43cdc2229e661211f1369087b3ff7baeb469b4e6c003111f330dfa58887ccd0649b8843cc9a42de655215f21a90bfa434c57c3003feddff97f5bbf800644de10879934c53cc8a229e86f9db7bf72f87fce000c447cc61a427e66890d0c427e18ffdf7effe5ffbe00003221f3352a90af90d485fc31ffbffdff8bff7ff8006443e435217f21a90bfa9b4843c301f7efdfbd3afdfb8006445ea6d210f5369087a93485bd4da421e810af9a44c5bc30000075f5dbfafcf8006247e285213f52a989f83dd76af6c452362c003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 40 44 0x486909fa454853cccccc38686223f3330e49b8883d49a42de64d216f52690b785fffbbfbb7bf77ff7000c09bd4aa42be435217f21a90bf8724dc441ea4d216f536908790d485fd149a42de8a3d310f085fe1da3c46483d5efb2001888f9c54853cccccd49a42dea4d216f21a90bf90d485fd0caa42bea6d210f4451e9887fb8f7be3e8ff9fb4c003111f33492908799870d0c447ea4d216f0b6ffdf97e97fbf3fc0018137856ef2ad9e51bbcab7000c093c86a42fe90d315f22a90af8421e10af993485bd4da421ee7bdf7bb53f27dd7000c447ccd21a427e915214f33330e49b8883cd49a42de15e1f5acdb83eb5bb4003026f536908790d485fd4da421ea6d210f432a88a7a0bdc6eefb8f6bf66c003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 44 48 0x333333352690b7a8d485fd49a42dea4d216f0bb63db16d876c7b62001810f90d485fc300371f5bcd6e3ebf800644dea6d210f114a62211fe7d87f5369f77def8006223e925210f30a8ad45622b5158000001890f9a2c9371087a93485bd4da421ea6d210f0cf8c8893d10c310ff3f6efddf9db37eb8006223e90d213f33333448686213f3081020400102040810001811785df7e7badcb7df9ef000c093d4aa42bea55215f42a90af84f7ff7f99ebfeffb3000c09bc3926e220f0c7ffbff72f6f7feec0019137a9b4843d21a62be810afa9b4843d13df9a994a86f1fa3e001888f99984b392d6365ace8000000c493c2b98eefdb711fdc00000624de6655215f52690b7844c993224c993264c000c08bc2d7ffffdb2dfffff7000604de12a54a942a44a952a4003022f0ae63fbf6dc47f7fda001893790d485fc86a42fe435217f48698afaab72b189f8421ea6d210f32a90af842be285316f52a989ffa7735ed94b51a73c003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 48 54 0x1840c183020c1830000000c48bc2e6beeedbcd7fdc00000624dea4d216f52690b7a93485bc3fdffecddf9ffdbbc000644de455215f22690b7a9b4843cd07a621feff9ec3bf1eeffd8000c447cce3a229e615bf4dfa6fcb7e8000003121f0a9d6bd12d7275a0000018127a93485bc8aa42be255215f5369087a8f4c43c310fb77aff5ff1df7fea0006223e66661464109279999a9b4843c86a42fe8889c3e5df3ff3bcbdde000c447ccccccccd49a42dea35217f0952a54a152254a95200181178ad45d6f9df3be6b7cefe001813f8724dc441ea55215f0c01dfbf3ef5fbf7ee00191178600759f8cf966eb3f000c887c33e32224f4085bd47a621e827d214fe0eefbcea97c7aa70006223e666661c343111f9850cec249e66a4d216f352690b7a8d485fd49a42dea35217f52690b786f7efdfaf78fdfbf7000c88bc86a42fe180157f6adeeabedd8003226f51e9887a1a954c0000034bf5b5fad2001911ffaa85a20fc7bbed6c003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 54 65 0x4929087a2c937108785beebf79d7afb8000000c093c26ebe026f0bff4fff6df7fd800000181279863fef3fbffb5e4000000c89bcfdfdbef2fe6fd8000001888fa43484fcd26258847ccd249b8843d21a427e7eff5ffbff1dee000000c447ce2a429e61ffaeffedfc5ffc000003226f48a90a79fbfe7feffcfdbc000003111f30fffabfb7ff75f0000001913785feddf7bff9bfe800000c09bcd21a62be7efddf7bff3fcf800000c447ce4a421e1c93711079a21484ffdff9ff7fe7fdf800001888fa284453c283241900c90648000006243e2cd016f083060c103060c180000181179154857d3dffaff3be7fdfc00001888f98bd4ff5a22f6b645fc000001890799ac343109fa954857d4aa42be6a6d210f0843fdfeb775de7fcfe00001888f9999a93485bd0a1a1884fc279bdefcef17bdfc0000604de455215f26698bf8954857c4fa429fefb5dfabf3de7d80000c447ccc2966cb3c59d2cc0000006243e10a142840a04284000003122f52690b78724dc441ea4d216f52690b7a042bfedddcfbff3bcfdc0000c447cccd4aa42be1060c182060c183000003022f52690b7a954857c3ff5ffbdbf8bfffb0000644dea4d216f57a9887a3bff5da5fcfebff00003111f38a90a7985cfcbb9bb733f4000000c493cd49a42dea55215f0840003000006100000018907a93485bd22a429ea55215f5369087a0a9f2718a7fb7b7eefd8dcbdf40003111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,50),(2,38)] 0 65 77 0x1a3f4847ccddfdbff7fe0000000001888f8b94e4fd7af7e940000000018137840d1a3428d0000000000c08bd24a421e515214f0043d22a429e925210f112863268010800000000066729b0fbde0000000000c09bd22a429f6f71fbbbf0000000000c447ccc254a95285488000000006045e14ebfffaf9c4000000003026f4929087ebff7feff48000000003111f345080878421e61087f3fd7feffc6000000003111f30a0050020004000000001890fbd4f088fa494843d24a421e6925210f3f3f6efdff9f000000006223e925210f49290879a494843c2ddbb76cdd9b000000006045e50d014f28a90a79fabf7be3bcfc00000003111f3160889f9f4853d24a421e2cd016f23e90a7a1f4853fdbbbff6fa7f00000001888fa43484fd22a429e6725210f33929087a24343109f8c94843e5df3f777e7f80000001888f9c94843ccfdefbff7fe7fc0000001888f9a494843cd24a421e16defbf2fdaff40000003026f33f3defbdfb9ff00000006223e617643b20d90ec00000003121f358686213f0b5d8b6b396577000000181279fb777feffcffa0000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,50),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,50),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed50 : checkOwnerSeed 39 50 = true :=
  Free.cover_seed r39 (by decide) top50

set_option maxHeartbeats 0 in
abbrev top51 : Free.Cover 39 (Cert.seedSt 39 51) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 0 20 0x22164857d4ca623ea51216f52890b7aae404fd47a621e271210f532908f860000037ef9fbf766000c88bc314f0000100100000000000640000170debfdfd22000c487d512427e8a4d314f1389087a164857c8ca423e471210f21a8087ab84043d5a2021e271210f52698a789c4843c000000004000000000190000014bf0b77dad8003121f1389087a94485bc486a029e289213f0857d47a621ea51216f52a989fa8f4c43c00000000220400800019000003df9a9b5ec10003121f3451c90bfa97404fc89a629e271210f15403e310f25a80a78aa31f1887800000000008000000032000002aef1cedfd70006243e27d310f52890b789c4843d4ba027e451014f22a989faae404fc210f0c43c444000006ffd7bfff2c00198878621e00000327e3f4fba6000c447c217f13890878964857d4ba027e00b7aae404fc8aa627e271210f51e988780000004000800000003200000036d5cef3dd0006243e265211f13890878a04853c4ca423e271210f22c80a7a9c4843c44e2421e24ad014f25480a789c4843d4e2421e10bf8000001462fa796e0003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 20 26 0xc87242fe188fa9c4843c86a429e108fa94485bd4e2421e10af9ac4453c000880002004008000190002eddfcada52ed8003121f52c90af9a9c4843d4a242dea51216f21c90bfa9c4843c216f0002000408010022000640003d873abddeeba000c487cd4a242dea71210f532908fa94485bd4e2421ea71210f538908790e485fd4b242beadd313f085bcca242de0002001013020044000c80003d09d11ebc970001890fa2b94c53c54a02fe10af860000bd5ffbed7bbe000c09bc215f11100000fbefdff7ddb0006621e10af8621e0000080480840082000c800026ef6c6f3f428001890fa1a9c4843d4ca423ea3d310f574808790e485fd47a621ea71210f51e98878a04853c0000000004000040001900002bde7a5e7b670003121f085bd4e2421e10b7a914043c9d2029e10b7a9c4843cc9a629e10b7a8f4c43c0000000080000000001900001fdb88fb7fad0003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 26 31 0x666a71210f33389087a94485bc87242fe188fa9c4843ccca623e8801e3ff7f6b794f8e000c447cd502429e6666639217f48698afa964857cc7242fea51216f0c01fefcffd7bbfbf40018127a94485bd21a62be10b79b04453c217f0030fb86d4eeff5d0006223e108798421e10878421e639217f30843d4a242de1087a94485bc216f35e88a7842fe00220c400a200200000c800b1a663c1b9c974001890fa3d4c43cc3001fbfbf5ddfafef0006447e445213f538908789a223109f842be6b9114f000200040c01b03000064003be776e3a81b9c000c487c211f54090a79ab74c4fd120198847d4a242de6a81214f52c90afa94485bd4b242bea59215f0c003efabf757f3ebc001911f99f4c5fd4e2421e18001941e32282d660003220f32890b792c033188f86001ffb7fdbfebff6000c087c91a62dea71210f0c000b162c50b162c4001911790e485fc87242fe459215f532988f86806c449ea3d310f35a88a7aad4453c00088010220440880019000000002034612c0003121f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 31 35 0xc30fed3fbffdde7800000644de66a51216f3332890b7994485bd4e2421ea71210f082fdf74fbe63f7dd40018127994485bd21a62be439217f451e9887a1994847c3bf1b23f857bdc5c001888f98423e2220ff7d77ffadfe000000cc53cd12222884fd4a242dea51216f5389087a9c4843d4a242de659215f52890b7a9c4843d4e2421ea71210f48698af9994c47d4e2421ea51216f0c5bd0caa627e80fa3ce2b89d5f0b2000c447ccd232429e6a71210f0c0fffdcf9f7dfb9f40019137a9c4843cca242de87186c429e651216f0d111888fc210f31a90a789c4843ccca423e665211f01bcffbb34d66fc70006223e6a71210f0c07f3faffe7e7e00000191378603debf7ef9f3f400000c88bcd4a242dea71210f5389087a9c4843c301d7fdbffd2bfb7f000644de439217f5389087a9c4843cca242de10af862de6c9114f36488a780b6abdebab83ecf0003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 35 41 0x19999994485bcca242de659215f32890b79964857d160198847c210f0857c34036224f32a88a7d7dedfc9f8fd3eeb8003111f33333332c90af994485bccb242be659215f32c90af85e8bf457a23d17e8a000c087c87242fe659215f0c01ff627fe46bfd8c0018927994485bd4e2421ea3d310fcff8f636d1cef3df0006223e6901211f33180908f9920a3bbefddffe6ffc000003213f332c90af90e485fc8b242bea71210f5389087a194485bd147a621e88a3d310f27a5dfbff4b43dc50006223e901211f3352c90af8452a54a152a54a952000c08bcca242de651216f0e51c8883cca242de439217f42c90af86806c449e8651216f32890b798a24c43c217f2bfdefb8b15e9bd90006223e666a71210f35389087a9c4843c20d1a3428d1a3468d0006045ea71210f0d00d8893c210f45389087a1a06dedfcdfadb16eb8003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 41 45 0x33333438066211f3352890b7a164857d4b242bea51216f52890b7a94485bc34036224f51e988789c4843d4ca423e1800000dfbe7efdf98003222f52a989fb756b5c33aff7f688003111f33308a3a51c28e1474000001890f99a164857d4a242de11474a1851c28e9400003121f0b53bd7afea77afff00018937a94485bccb242bea51216f428066211f428066211f21c90bf90e485fd21a62be665311f0c5bd14aa627fddd0e52f42ddf6b6000c447cccd222427e666661c445111f9994485bd4b242bea51216f0a3771ba8d546ee374001810fa14033108fa9c4843d0b242be90d315f52890b7842bea3d310f452890b7a954c4fd47a621e0ae33f7e2a6d7b24000c447cd202423e881214f3344888a213f3352890b7a94485bcd4b242bea51216f21c90bf90e485fd4a242dea51216f0c5bd14e2421e659114f32c88a7862de81887b67c955750ff17c18003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 45 49 0x901211f08f1e3c68f16300000001891798423e666a51216f458066211f51c90bfa94485bd4a242dea51216f459472210f0e51c8883d4a242de439217f21c90bfa9c4843d4b242be810b7a8f4c43d47a621ea4d314feed4f427447af65c0006223e666701211f33332890b7985afdf7573eabf7dd6000c093d4a242de0fdbbffddfa77ffff8003026f52890b790e485fce1a62be180357cd1feea79e38003126f4532908fa0600001f7739bcfebe000c89bd47a621e1887a66eccddcd8de7e850003111f3333333328066211f21c90bf8728e4441e8b00cc423e1803dc7deb6fb0ffd0003126f51e9887a270eeefdefa377fe38003111f3328c90a7999a94485bc3ff7fffbe7ddfffef0006447ea51216f52890b787f7ffb77debff6efe000c89bc87242fea51216f5389087862fea71210f51e9887c7dedfdb08fb7fed0003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 49 55 0xcc2ef979db3f1be60000006249e666a59215f52890b7a94485bc2f45fa0bd15e8bf400006043ea51216f0c01fef6ff777bbfa0001911fa94485bfbec3f69f57bbff60001888f9ca4843ce32429e6611dbe7f1b7efe74000003120f52c90af851e6be14d7879af80000c093d4b242bea59215f0bfffdbaeff7fb7fd000181379853fbc257780fef098000c093d4a242de90d315f5389087842de9d5dbd137e3ddf6b8000c447ccccccd60198847cd4a242de1fdffed9fbaffdbbf0003226f0beffffce7d7ffffc80018137a94485bc87242fea71210f54090a7a434c57d14a242de8810afa266def99db8ea06e70003111f3333308abe55e2af157ca00001890f990e485fd4a242de439217f538908790e485fd4e2421e6a51216f45389087842be8a55313f8ff5db9f95b4a5db0006223e6901211f30972e5ca97265ca0000018917a964857cd4a242dea51216f09d7fbfc8ba7f7fb340018937a94485bc87242fe0ddfff797baffef3f0003026f53890879c34c57d4b242be10b7a267eef614eaf77bae8003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 55 72 0x33480908ff5feffdffaf800000003111f0853cd202423e7dbfbff7eebf00000000c447cd202423e7ddfbff7febf80000000c447cd112427e6901211f444909fa404847d202423fdef3f57fe3fc0000000c447d222427e167d6fcdede9f80000003024f480908fa404847cfbef7feffd5f80000001888f9c64853d232429e617fea9fdf52ffc0000003024f480908fa9c4843ebf77fefed7fa0000001888f99998421fdfdbff7febfc8000000c447cccc211feff5ffbff5fee0000006223e729210f31468ae017f33eff9ffbbf5fef0000006223e901211f180908f99f7f6ffdffaff7c000003111f344888a213f333eff8ffbff5fefc000006223e61c445111f851a346851a3468c00000c08bd4e2421ea89213f0843fbff5feffd7d9f800001888f9987ffda7f7ffbbcf000000c89bc2f5ffbdb9e9fffb00000604de459215f0b2fd464faa4bf540000181279f77edfdff0ff7f800003111f330847c28a5852a29514b0000006243e61fbf7e7dfbe7efdc00003222f52890b7a94485bd4a242dea59215f52890b79aca391087a94485bd4e2421fdfa38e6f8bf5ff00000c447ce02423e68b28e4421e6891114427ea51216f4326a09fc033108fa44484fd4a242dea89213f0843d49a629fdbf9df7ee9acdf80000c447cc29696124f3352890b79ac033108f87ffffcf3bfbffbe40000c89bd4b242be179afdbdff25fbff00003026f0cfff7deedf5effd800019137a9c4843c215f44544909ff7e6eadebabf7e800003111f3380908f9989c4843d4a242de188fa73fefddffadf77e80003111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,51),(2,38)] 0 72 77 0x1464853d202423e4b5013f49490879404847c010f480908fa404847ca32429eddf9dd5de8000000000c447ccc4ebff77effd4000000001888fa404847ca32429e919214f3cffdffbbf58000000006223e911213f0847cc652421fddebff7feb800000000c447cd252421e6901211f480908ff3eeffdefaf000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,51),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,51),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed51 : checkOwnerSeed 39 51 = true :=
  Free.cover_seed r39 (by decide) top51

set_option maxHeartbeats 0 in
abbrev top52 : Free.Cover 39 (Cert.seedSt 39 52) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 0 22 0x6add313f085bc216f085bc0000000040080300001900001fbdf6be7f170003121f54290a7a8f485fc300002d7f6dfb7f5a0006043ea3d310f57280878600007edf7bfbeefc000c093c54a62de180000fbf9effff1f0003226f146909fa0000010002000000000320000357de1ddbf160006243e275210f313a9087a9d4843c9ca629ea61013f13a90879334053c4ea421ea75210f51e90bf842de0000001000004000000c8000051d6b75752f8001890f89d4843d4c2027e2a3d310f26280a7895485bc34e6a221f13a908780000002004090030003200000f7b6d3897980006243e275210f51e98879164053c4ea421eabd013f51e9887a8f4c43d47a42fe18a7a000000004008000000032000006776d6d5f260006243e44d314f005bd562027e18a78000000000500041000320000037fed5dbf340006243e275210f262809f8a1405fc217f0c4fc30000013cfdf79fba0006049e0000005000014000000c80000055fb7d572e8001890fa954c4fc4ea421ea3d310f530809f8a14853c010f151e988792f4053c4ea421e6a3d217f13a90878000000ef47abed80003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 22 28 0x15ea621e666a75210f0c0003040c103060000018117a95485bcd5ea621ea55216f52e90af8974857d03001ff747fcf8bfde0006049ea55216f14a98bf8a54c5bd4ea421e1b92f011faac405bc87a42fe45d215f14a98b7868474449ea75210f0d192888fd47a621e10b79ae4453cd72229e10bf8002080108010420000320000400100d504a20006243ea75210f53a908790f485fd47a621e6b5114f0004100090020040000640017debed9f9bf58000c487cd55e8f8c43ccba42bea55216f22e90af80020001080100200003200037f55e1fdefbe0006243e6a8d213f353a90879a174857d4ea421ea75210f53a9087a8f485fd4ea421ea3d310f51e9887a95485bc50a621e0000000020040080000c800086d6d17f5d2c8001890f842be10af860003be77f9ff74ec000c89bc215f0857c87a42fe10afa9d4843c215f00001000100200400006400035efdd9d1b678000c487cd4ea421e85d215f51e9887a95485bd49a021e4f1014f53a9087869cd4443e10b7995485bc0000010000000000001900007787467efe5f0003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 28 33 0x3353a9087a214853d4aa42de6a75210f52e90afa9d4843cd4ea421e43d217f21e90bf995485bc844000ffcdfb7dbdff800190a78a94918bfa9d4843c216f13a90879b34453d147a621e07335677d86be930000c447cc301bdfd7ff5fb0000000644de6a5d215f32a90b7995485bccaa42de63d217f15880bf99d4843d4ba42be1087a29d4843d0d92229e802777eb8db703f5c000c447ccccd4aa42de610057af1ebc7af5eb0003022f48698af9434c57d21a62be29d211f413a90878071eabfa6eeefdb0003111f33446909f99a95485bc210f0843c210f52a90b78a7405fc210f22e90afa95485bc210f0843ccaa42de10878010fea6e4ea7bdd0003111f3315098b7aabd1f1887868c94447e43d217f53a9087869cd4443e275210f57298a7a954c4fc00000004001002000019000dffbd763cbe1e0003121f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 33 39 0x66666655216f32a90b7a974857ccba42be655216f32e90af90f485fccba42be1087a28f4c43d7fa9fc9f83d3eef8001888f9999a974857ccaa42de65d215f53a908790f485fc87a42fe1807fffbf9ebeff7f0003226f433a908784dc8c249e81ef7fcfbda327f78000c447ccccc7a42fea75210f32e90af8637fffeffdb5ffff8000c893c87a42fe475210f52a90b78601f3faedeb63f5d8000c89bcc92427ea55216f37298a7995485bc217f17fb7f55e19db7b20006223e666689151c427e6a75210f52a90b7a9d4843cc7a42fe63d217f53a9087995485bd4ea421e655216f0c3bfffdffe67fff78001911f90f485fcc7a42fe29d211f53a9087a1b94c53d47a229e0ba7a0ee83ab9d78000c447ccccccccc204387061c1870e1c0006045ea5d215f081e5bfdcb77b96ff8001812784077fbafddbceff74000c087c87a42fe43d217f21c90a7a434c57c210f53a9087a042be639214f431c88a7810d9fbd66941d970003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 39 43 0x333339690879999995485bc263fb1f58dcc7f63e0006043e655216f08a845402a11508a80001890f90f485fc8ba42be43d217f0c03fffdff76efff78001911f86f4bc249e1087a9d4843d14ea421e10af9974453d4ea421e82ed6eeed0370372c000c447cccc20b905d02ec1700000006243e108102000800200000003022f352a90b79974857c87a42fe43d217f21e90bf99d4843d15ca629e93db676ffdabb7e78000c447c218306041810000000006245e666661733cde279accf0000003024f3332a90b7995485bd4ba42be675210f33a9087a2295485bc216f0c000071df96fcf6e0001890fea71ebabf2faae5f0003111f482908f99999872cec441e6617fbbafb4fc775f000003026f30840810004001020000018117872cec441e655216f52e90af995485bccaa42de43d217f0c03f7fc3fe7f07fd80018907a9d4843ccd2423e6651114f13a9087a2f4338ef47abed90003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 43 47 0x66666685d215f30bffffe9e7f7ffd7d80018137990f485fcd4aa42de88a3d217f0efabf79ed7cff2e0006223e66666665d215f351e90bf8377beeef5d9defbb8000c093ccba42be43d217f22e90af86015f9afcd3e2bf34000c887c54a62de180000fbf1effff5f0003226f146909fa2bf4fabe70eedfcb0003111f333352a90b79974857cc4aa42dea55216f32e90af872cec441e1cb3b1107a9d4843d4ea421ea75210f453a9087a8f485fc216f0c000075e976fd2ed80018927ebfcea3a96eaea5f0003111f3496908799985cef638de433bc000000c093d0ba42bea55216f52e90afa95485bc87a42fe43d217f21e90bfa9d4843ce1a62be43d217f421e90bfa20a3484fc310f13a9087c3ddd7bd969c4bcc0003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 47 51 0x71d214f333321e90bfa95485bc87a42fea55216f22e90af9c34c57d377cdfd5787f7fef8001888f9cb4843cccc29ff0ff27fd3fe0000006243e61443d092799974857cccba42bea55216f0b79aff9bcf35ff778001893790f485fcd47a42fe6a75210f451e9887a8f4c43d14aa42de285310fd5f21b4b45fd74b20006223e670d114f330a7de3ed9f74fbc000001890f9974857d4aa42dea5d215f0e59d8883c26f15ff77dc2bffee000624de43d217f22e90afa9d4843c87a42fe43d217f457298a7a954c4fe7b6ebddbb3a37cf0001888f9999a174857c923a18853c87a42fea5d215f52a90b79174857c87a42fe1fafff7bdf4ffefff0003026f21e90bf90f485fc8aa601ff6ef65bfaddfc000c89bd4aa42de8a75210f52a90b7a8b93918a7efddf63446dcd2df0003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 51 58 0xe62229e66685d215f22e90af99aa3484fd4ea421e18a7efecf73df6fefac00003111f330bf8dfccfe77f00000001890f9a974857c8ba42be275210f52e90afa295485bd4aa42dfbe776effdb7a7f40000c447ce3a429e666a55216f0bfdabedb577f6afc00018127855039d69a8073af20000c49bce1a62bea55216f4def3f37f6dfddfb00006223e11bdedeb6f60000000003121f30e2a3888fccc2fe7ffd69fcffffd0000604dea55216f52a90b79174857c8ba42bea55216f53a9087ab94c53d7fc7f5b7a757fee0001888f99c74853cccccc21c387061c1870e1c0006045e45d215f09dfefa9fbb7df5ff00018137843a73e44e78e9cf98000c093c87a42fe45d215f48698af8a14853d47a621ea75210f44e5bfe7aec79fc3c0006223e92d210f33330a3ff7b47c77ef6c000018937a95485bd4aa42dea55216f0dfbfffcfff2ffff78001911fa434c57c87a42fe8a3d310f13a9087e73df78fb67e7fd60003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 58 76 0x210f339ffbff7fed0000000006223e4b1014f28e90a78cb4843cf7fedfdfdb6000000001888f8403301880c8000000000c487c2effbfd79fdc00000000604de61b7ffef9dfe6000000003226fcffbff7fecc000000006223e91d214f48e90a79474853cf5feffddfb7800000001888f99a4b4843cf6feffdefb7c00000001888f9987dbeffebf9bd00000000c89bf77effdffb7e00000001888f999cb4843d11a427fbdf7feff5bf80000000c447d25a421e92d210f33df7bff7fedfc00000006223e915213f1178763ff9a7f7ffdbc0000000644de66885214fdfbbff7fedfc00000006223e617fedafbdb4ff80000003024f0e2a3888fcf7f6ffdffb7f60000001888f85aedd6ef759000000000c09bd13a423e6875210f34dfebff7fedf540000006223e71d214f30e59d8883c20f707b43dc1ee0000006043e89151c427e17efbdf9ffafbf0000003024f3446909fa1d4843d7fcddcffb7f58000001888f9a0cb3b1087857df66ebfc9f7e000000c093d11a427fbff3feffdbfbe000000c447cccd0ea421e6a8d213fdff9ff7fed7dd8000006223e66685d215f22e90afa9d4843cf3febf9ffb6f7f000001888f99a174857c2bfe35f71adf8d6000006047e885214f546909feffdbfbbf6fedf000003111f3333448a8e213f52e90afa95485bd4ba42be89151c427e45d215f52a90b787151c447e6af5310f53a9087a6af9d8bfb0fee7000003111f3333330870e14187061c38000018117a95485bc2ff96df72ddfe5b800006049e11f96c613362d8c800003126f52a90b78a34c03f97dfcf6f67e00001911fe72defbd66fcffc00003111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,52),(2,38)] 0 76 77 0x92d210f328a909f9affdf7bff60000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,52),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,52),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed52 : checkOwnerSeed 39 52 = true :=
  Free.cover_seed r39 (by decide) top52

set_option maxHeartbeats 0 in
abbrev top53 : Free.Cover 39 (Cert.seedSt 39 53) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 0 22 0x351e9887a9e4843d47a621e243d014f53c908798a84847d5ba627e10afa8f4c43d5ba627e0000000000020000000c80001bbf9734a59b0001890fa29e4843d4ca027e441217f15563e310f226909fab94043c52a62de8a79210f00000002000200400006400007dd9a2b37e38000c487d5ca629ea79210f532809f8ab0404fc87a621e291213f0d41b8887c0000180201000000001900000c6dae9de79e0003121f14e80bf9134c53c89a629eac1013f13c90878a94c5bc00003bff66effc70001888fa8f4c43c4f2421ea41217f52c809f89e4843d4b242de10b7842fe0000010060880900000c80000198f26ef2590001890f842fea55313f15463e310f10d41b8887c210f085fc217f0857cd47a621e000004dfbbb16ea8000c447d4aa627ea59216f005bc4455a02de289214f0857c30000009df9f3bf780006049e289214f0c43c000000000000040000190000007e6e6d7b240003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 22 28 0x542423eae5314f52c90b7a9e4843d4f2421ea59216f23090afa96485bd4f2421ea79210f53c9087990485fc4f2421e859216f000820002004148000064000f38ae33d742c8000c487cd4f2421ea79210f53c9087a9e4843c8da423e861215f0843c215f13c90878004000010020040000320006fe4fc5e9d75c0006243e6a59216f30d41b8887c99a623eaf1010f0c001ffafef75fb5f00019137842be261215f52c90b7a8f4c43c4f2421e62c124621e0000000240080100000c80019bbdb33cf90a0001890f9842be10af842be10af842be10b7842fe0000008840080100000c8000fb86d66efd5d0001890f9a96485bc8b242dea79210f26880a7842de0000000840080100000c80007bbaf66afe5f0001890fa2134c53c216f0c0003f3fe76ffc7d00018127a9e4843d5d2021e12437013fa8f4c43cc000010810000004000190000652fc6ddf6b60003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 28 33 0x1a284847cccd4b242dea79210f32090bf996485bcc8242fea59216f32c90b791e4843c8f2421e1017f9f2ff2f1fe7e0003024f22090bf910485fd4f2421e661215f32c90b7a0a24c5bcc7a621e188781a9e84e88f1ecb80003111f33352c90b79a9e4843c88242fe8a79210f14a98b7a09e4843c071ffbfb73ea7c70001888f8421e61807bff7f3cfef0000003226f30843d21a62be10879184857c210f0843d21a62be10878421e291213f436288a7804bbf7fea687b8a0003111f343c908799a96485bd4c242be641217f48698afa96485bd4b242de1803fff5ffead7fd60003223f53c908789e4843d47a621e88006b5c37bbf5f688000c447ccd5ea621eadd313f352c90b786887c449ea79210f005fc53a02fea59216f21e90a786887c449eaaf47c621e18004be67eefb85f20003227f0857d4c242be8dd313f31e98878984857c000400002204405000190003377642a911140003121f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 33 37 0x33332c90b7a9e4843ccb242de659216f0cf7edfbf675fb7ef0001911f91e4843ccb242dea79210f33090afa8f4c43c310f3ef6fedc4d5bff680006223e666a79210f332c90b7863feffddbfb5ffbb0000c89bc30fd6fcfaddbf5bf40006049ea59216f22090bf910485fc303bf7efdf9b7efdc0006445e180400c08008100300003124f0843d4b242de8441217f0857d4b242de661215f416f7ceedcd1037380006223e6187dbbf7efcebf0000003222f3349090a799996485bccb242de479210f23c9087841bbef977db2efbe8000c093c88242fe441217f22090bfa8f4c43cc7a229e864d314f0bf1b23f85dbdc5c0006223e6666a59216f52c90b7996485bccb242de659216f0d10f8893c4d927805fccb242de659216f53c9087910485fd4f2421e2a1211f413c908782f3d4756a15dfb60003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 37 42 0x1998730f4441e6659216f32c90b787ffffb9f79bff73e8000c89bccf2421e1a21f11278421e659216f22090bf842be6a3d310fb6f6fe6fcdd8b75c0006223e6919213f333330bf9557b2a87e5000000181279996485bd0c242bea59216f43987a210f33c90879984857ccf2421ea59216f0857d0caa229e655114f32a88a78621e2b8cfdf9a9b5ec90000c447cd242429e6111224409102440000003022f53090af9996485bccb242de176affe55fcdabffa0003024f32c90b79184857d22a55dfbedfeb3f7dff8000c09bccb242dea79210f53c9087a042de6e9114f085fcfddec39d46ef75d0001888f9999999a9e4843cd4f2421ea79210f32090bfa9e4843ccb242de659216f32090bf91e4843c8f2421e8708dc423e441217f22090bf9a229e4843d47a621e10bf9f9898518a69e5ba0003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 42 46 0x498908799985fcaabd9553f28000000c093cd4b242de17ef7fd6e7ceffbdc0003026f52c90b7910485fc256dfdeb6a9bfbf6c000624dea59216f53c90878401dd8cec7363bb18000c487c210f414a98b7a29e4843e5bcffbb34566fc70001888f999999a984857d4b242dea61215f33090af8492d494a4b125a928000c487c88242fe441217f0c04fefba9f5ef53f00018907a96485bd4f2421e1a837110f9ff1ec6dae9de7be0003111f348c9deff7f7f9e8000000003223f308e7ce98f8d39f00000018127996485bccc242be16cff7d1fceb3fdf60003024f52090bf9184857ccc242be659216f33c9087a1984453cbfdddaf477cffde0001888f8b9404fe62421e6731210f3309518a895462a30000001890f99a984857c924228853ccc242bea61215f0f7efdfbb767dfbf700019117a96485bcc8242fe1feffff7fe6bfffde0003223f22090bf996485bccb242de679210f32c90b7a042de810bfc5d8d331e4dde4ba0003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 46 50 0xccc2887a124f333353090afa984857d4c242bea61215f52c90b7843361990c9866c330000c487c88242fea59216f0c05fcfbb7b6efe7d0001813f842de810bfdd61f705acddfeba0003111f33353090afa96485bd48242fe121d90e487643b21c0003121f352c90b785f7bff9efeb7ff7f8000c09bc88242fe441217f311e9887dff3fd5362d5ffbe0003111f3330bf62d7ac5a7d800000018127999984857d4b242de17bdb356d9ef6cf600003123f08993260c993264c800018917a96485bd4c242bea59216f09f1af896c63e35f10001810f8586cc3461930d9868000c487c88242fe100fefd2dbafdfb5e0003026f53c9087a1a5dd0e52dc6ddf6b60003111f3333458c92213f322090bfa96485bc88242fea79210f22090bfa9e4843cd21a62be2a1211f53c9087842bea3d310f52698a79febb77e2e694bb60003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 50 55 0xcccc231b18c8c6c6360000006243e66a59216f53090afa90485fd4b242dea59216f52c90b78a24853d4f2421e279210f444bab5ac1bddfbfb400006223e664a1211f09ff8ff87fe3ff0000001890f9842520109009480400000c48fd4b242dea59216f52c90b7a96485bc8c242bea59216f0ff7fff9ff75fffef0001911f910485fd4b242dea79210f453c9087a290485fd04f2421e259216fbf479c5719ebe1640006223e6666a59216f52c90b7a984857d4c242bea59216f22090bfa184857d4c242be1087842be8279210fbef6fe0fc5e9f75c0006223e6661453f0927999a96485bcc25f9fead3fd7e7fac0006049ea59216f52c975ffdf67eaffbeee0003026f52c90b7910485fc303effe9fbdd7fd7c000644de180fddd2bf6f9ba760003226f0857c4c242bea59216f451e988789e4843c4440000035ff5ffbfe000198879bb3376b6679fa140003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 55 63 0x39890879a184857d0c242be261215f0a120808fcd0a11b8847ceffd6e3bf57efe000001888f9c84853cc2a0f49841e93280000006041e6a79210fbff6fefdddfbfc000006223e6666151a3060d1a3468000003022f0fffddfbb7f7bff000001913785cfb4fdff9b6bfc00000c09bd112429e2cd301ef7ebfbddbfc00000644de10af9bfbaf7eeef9fb000003111f330f7edcfbf7e7df80000019117a96485bd4b242de1c649111f9184857c2eddf3cbbedb77d000006049e777ef7c7f1bf7fe00000c447cccc25d36caa6dd74d8000006049e1afbfef4b2c7dffc00003027f23090afa46484fd4b242de180ffef7ff6bdfbc00003223f57a9887aa4484feff9b7bff34edfc00001888f9c6484fce62229e68a1211f3352c90b7a984857d4b242dea59216f52c90b78730f4441e17d7f972ff2f5fe600003024f53c9087abd4c43d4b242de279210fbb53e2bf15fbdb400006223e62f1116f3353c9087a96485bd0c512429f3fefedffb9f77e80000c447ce42429e6613f99fd4fee7f00000003121f09ddceea7773bb8000001890f9184857c8c242bea79210f3457298a7cf5bfd7feee9ff980003111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,53),(2,38)] 0 63 77 0x3333ff7feffdc0000000006223e931210f329090a7a4c4843efddffbdf74000000001888f99484853cd242429f3faffdffbb000000000c447d232427e6731210f39890879d7fbff776ee000000003111f344490a7994c4053c013f448c92213f3989087dbf3f57fe6f000000003111f33456809f99ddfbbf7fee7800000003111f4989087a4c4843d122427e61c251110fdefbff7eecfc00000003111f3333bef7feffddf800000006223e6613cbde56f2e7900000003021f3bf77feffddfa00000006223e831994427e731210f0bfedefbbff7bc0000001813784ff4fddf9fbfe0000000c093c2f9b3e6cf9d3e00000006045e615e1ef07786bc00000003021f3afb7eeefcdfb00000006223e612d0b160d8a46c0000003023f0fff7f73ef77fe0000001913798421f7faffdffbbf30000000c447d232427e17f22af6554fca0000003024f0fbfbdbbff77fb000000191379dff3ff7feefde0000003111f39090a785faeffd5ffbebc000000c093cceffdffbbf77ef8000001888f9a2cc3d1087a24649109f998c86f12339511ca8ce50000003023f448909fdff9ef7fecfdf8000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,53),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,53),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed53 : checkOwnerSeed 39 53 = true :=
  Free.cover_seed r39 (by decide) top53

set_option maxHeartbeats 0 in
abbrev top54 : Free.Cover 39 (Cert.seedSt 39 54) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 0 22 0x2934c53d51a429e27d210f56e989fa91485fd5ba627e461014f22e80a79104053c9ba627e18bfab74c4fd48a42fe2d1316f56e989f8a74c5bd4ba42de0000c0501b026060000c80000151840ca0020001890faa5484fc50262dea95213f54a909fa09f4c43c55262de455014f13e908788ab4c43d58a027ea5d216f40857c55262dea4d314f085fc4fa421e0000320640cc1080000c80000022244049800001890f89f4843d1ca629e8a65215f27298a7a97485bc49ca629eab9013f27298a7a994857c215f13e90878629e18a7800000c1783d07c00003200001c01040440000006243ea4d314f0c000036efd7bf7e600019117a934c53d49a629e2a9316f22698a78600001bffeaffb7b0000c89bc89a629e44d314f55a809fa0a24c43c215f52698a7a00000240202d00a0000320000081a91a10e100006243e10bf89f4843c3000005bb74eddba00006045e44d314f085fc217f22698a7842fea5d216f085fd49a629e0000038a71ce39c0000c80000104800410020001890fa97485bc4aa627ea65311f52290bfa934c53d4ca027e455313f52e809f9114053c489a629e00879154c4fc89a629eacd311f52a989f842de27d210f12a989fa934c53c000000a314228c40001900000009000820000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 22 26 0x2a5484fcd5ca629e18000a0f59841e3200003220f53e9087abd4c43c215f52e90b7a9f4843c215f57a9887842be18003fcff5efff1fc0003026f0857c215f14698b7842be10af8694a4447e18001feffbe7bf7fc0003026f57a9887842be10af911485fc215f11100007d7ffcfeeef80006621e810af80011022004080100003200008880090026500006243eadd313f357a9887abd4c43c8ba42dea45217f52e90b7abd4c43c8ca029eaae49c629e445217f26a80a7a994857d55b958c4fc210f22290bf911485fc216f56e989f9b94c53d4aa627e000680881b030000000c8000090a0c000cac0001890f98a34853d0aa627e10b7842de27d210f53e9087abd4c43c8c2029e10b7842de10b7842de1b221011fa910000f6dffefbfddc0003014f57a9887842deadd313f40c000077f5d57beee00018937842de000280d810016040000c800028002160c2840001890fa19a17485bd030000bdffd5fff8f80006049ea7d210f22290bf86000083d66105a8c0000c883d148a42fea45217f53e90878600001bf7ebdfbb30000c88bc000102a35520a400001900000a238419402c0003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 26 29 0x33452698a7aa94847d4fa421eaf5310f32498b7abd4c43d4ca42bea45217f22290bfa9f4843d1ea621eaf5310f152908f8a94847c3003efdfbf5eb5fb80006445ea7d210f152908f842be10b7a97485bc300001dfbf5ef5fb80006445e880022085188300200000c800a1a0000404a840001890fab74c4fccd5ba627eaf5310f52a989fa9f4843c8ca42beaf5310f22290bfa944043d5ea621ea7d210f22290bfabd4c43c88a42fe1800ffc5bfeab5ff40003024f47a9887840002000810204080000c08bd55b958c4fd5ba627e88e5314f0002606809813030000640002220c08050810000c487cd5ca629e6a7d210f57a9887a9f4843d48a42fea45217f53e9087a9f4843d4ba42dea51010f57a988791c4047c8fa421ea51013f22090a7a3d4c43c3000fbc3ff5c7def80006049ea7d210f0c000a51d2869454a0001890fabd4c43d4ba42de18000229f8496c53c0003226f415098b78a34c5bc0000010022044080001900079802800b20040003121f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 29 31 0x6622e55c62fe66a5d216f48698af8694a4447e1807cf8be7c5e3ea80003223f0d294888fd48a42fea5d216f48698af860077d39e99f0efa0000c887d21a62be1805ffefdf6febffc0003221f23290afa91485fd4ba42de1807fdefedefebffc0003026f52280bfa97485bc8fa421e90d315f53e90879194857d0ca42be445217f0c037333b991d4cce0001811f8a74c03fff6ffa7e7ede00019137a06a4e4443e10af842deadd313f34e98b79ac4c5bd1000a1a0000404a840001888f8ac4043c5a2221e222a1010f57a9887a96405fc116f1128488bf942445fc9ea621e20803bfeef7efd6ffc0003025f18488bf8600fbf3efdbbc7ef0000c08fd4c2021e509117f2688887ac34c5bd4a2029e1b52701278ac34c5bc9ea621e1803dfedefeeb7ff40003124f57a9887a2002de4ad1110f24236698bf9299445fd00004000410080000001900010000640200000003027f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 31 33 0x19a294847cc58a6031283d661078000000c883cd4ba42de6a5d216f52290bfa994857d4ba42dea45217f52290bfa97485bd4fa421ea5d216f357c66017f09d99808fd4ba42dea65215f23e90878406fafbfff9e5fff0000c09bc88a42fe441214f52e90b7a97485bd4fa421ea45217f52e90b7a2222208a94b1887a934c53c083cc01400590020001888f9998421e180f7dcfbfefda0000003226f33354a909f98421ea65215f33290af8421ea5d216f134642214f53290af9994857d48a42fe889017f14a80bfa97485bc210f0843c8a2427e1087911485fc210f22290bf8601fe383fc387f8f0000c093c210f52e90b78600174973ea92a7d0000c483c50a62feaf5310f14098b7862fe88a4d314f14a98b780008883020142040003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 33 35 0x66891d2c427e1873f7efdfae600000003222f353e90879a994857ccd0fa421e6a65215f32290bf8417ddbafbb39f76f0000c093ccba42dea7d210f32e90b7861ffef9cffbbdf3b0000c89bd4ca42be65d216f32290bf9974c1ffdf27eb77be4e00018137911485fc30bfffdfff8dfff780006447e445217f32e90b7911485fc49d158c0bfe475df75ff260001813f8421e865215f48698afa9f4843d4ca42bea7d210f457a9887a2b54453c55c938c53d0217f006c2000b04000a80006223e6661c74b111f860ef5fbf7ebdfa000000c88bd0ca42be688d214f315a983ee72ed5ed4e5c00003026f52290bf997485bc3059941ab3083d6600006441e65d216f32e90b7991485fccba42de65d216f32e90b7991485fc56202fe445217f23e9087860a77d3be91d4efa0000c887ccba42de445217f33290af8a34c0bdfb73e969efde0001813f911485fccca42be90d315f22290bf911485fd0cba42dead1114f4432698a782944440048013280003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 35 37 0x199999999a9f4843cccca42be65d216f33290af99997485bd4ba42de18fff4cebdebe99f40003226f33290af991485fc33ffc7dfe3d7f1ff80006047e18efc7effdcb8fffc0003026f087fbb67f765feeda000181278677fffbffd8fffef0000c88fd4ba42de445217f0c7ffb77fef4f6efe0001913786033abbeff2657fd0000c49bc88a42fe1803fbe767abf7cec0003226f40c003bf7efd5bf7ee00019117991485fd0c8a42fe8827d210f32698a780018a238419402c0003111f333329290a799a494853d24a429e6666525214f0c3dc7c7ff728fafc00019137997485bccba42de645217f32290bf863ffef9dffb7df3b0000c89bd4fa421e65d216f33290af841bb76addbb76edd0000c08bc31faffdebbd1fffd0000604de65d216f32e90b7997485bc882429e1038dfe7f4e13fefc0003126f48a98167c6fef6cb8ffc0003126f094a18405fb567fa6afdae000181bfabd4c43d11ea621e10afa2a5484fcd6a62de1887a0204500042c187080003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 37 39 0xa4a429ea8d214f3084fcccccc37faffdffecff40000006443e91d213f333290afa47484fd4ba42de665215f52e90b7991485fc56a6fffafbb9f9f5ff70000c09bccba42dea65215f52e90b7a97485bc35ffb7dffbcf6fff8000604de12f3f7ce7ee3cfdf40003024f22290bf9194857d4ca42be18fffdcfbfe5fb9f40003226f48a9813efcfc3e79fbf80003126f33290afa94484fd4a2427e8af5310f32290bf84e094249e88a7d210f57298a7a2200282a3081940040003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 39 41 0x5da22be8ed115f0beb7f73fbd7d000000018917a3b4457d1da22be8a9010f38a88b78021e2655115f0b7fff37ffd7ffee00001892793f4443ccda02de1bf230907836fedf9bfa3f6fed0000c087d4aa02de92d317f38a88b7945445bc62a22de715116f17a98879c5445bd5ea621e8229d117f117e46110f23a88bfa914443d48a221e888f50601a9ea0c0350000c05fc37fff7ceff8000000000644de666666611bc30ce184f0c0000003023f328a9ff56f6edfcafec000003226f33333290afa97485bd48a42fea5d216f52290bf9994857ccba42de17ffffe3efcfffe7c0003026f52e90b79994857d04840001340020000800019d7fff897dcbfffcc0003027f48a9ff57f6edecafedd80003226f22290bf9994857c88a42fe445217f52290bf911485fc300004014080080280006403ef5bd7e3cebfa0000c4dbc88a42fe67d210f4457a9887a9f4843c216f4437488a7a2211824a80040220200003111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 41 44 0x2494857d11a42be08b7a254053d1e2229e8f9115f37888a78221e8a9010f49088b7948445bca4222de0cc3d0107997405bd16019804bc1e0a669c10cd782980006041e4b08a4221e2921116f0797efd7be76fdcbe0001811fa48445bc55f918043c4e1202de705016f38698b7821dfbf3ef5b2f7ef0000c08fc88915ba629e8ae5315f45288887e0877808c00ef2100003017f1828887a494857c60a221e148e91c23a47000000003121f0bf7ebf7fd77e00000001892fa414443c4291d2384748e900000006243e6f5115f1828887883fffeaaffbbfff540000c09fce3a22dea59016f148e88b7837efdfbe7abdfbf70000c08fd25a62fe2b049c221e0ff7ffaffcefefff40003022f38c80b789c7445bd5c2021e86f5310f2005bd49a221e48a4d315f453288a7a271b29044e365200003017f114868897a43444bd12a429e881017f18088878221e2a1010f37888af9404443ce3222de17fffaafff4fffeb00003125f38c88b792c02508878870094241e519116f0ffffff1f7b7ffffc0001893f90c42d008783efdfbb7ed9fbf7e0000c08fce3a02de22b0094221eaf5310f56e80879c34c5bc3007df9f7eddebf780006247e4671112f241588087a21138982a227132540003017f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 44 46 0x48e90a7a404457ccd202fe17fcadef97aff2c000003125f113e80b785fff37bf9fbfcfe00000c493ca5222de689010f33680b783ffbff9fdebff7ff0000c08bd4b202de0f8ff1ee37c7f8ff00003021f1060f59941ab3283d6000181078318c4041e6f5310f35744e112f0c07f777bbf5cfeee00018917a90445bd5ea621e26f5310f38088afa2964443d152a029eae5015f453488afa954c53dfee0120bf5c0240000180bfa3f4457d1ea22fe889017f1868887a3f4457c45aa22fe2a1010f33680a78c34443c4a4a22de0fbdffe7bbeef7ffc0003025f39288b78357fabbd4faaff570000c08bd06627845fc37a6e124f217e46010f38880b7a49445bc8307fbddff79efef78000624be70d316f24688bf8802de48a6d114f453688a79cb13878386270f00003017f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 46 49 0x925215f38288a792434457ce3a221e44681016f25c88bf94b4c5fccda02de65d016f52688b788a0c7330887a48405bd49a22de0bc2d012f8a93445bc300f9f1e7cd9d3e780006247e4b9117f4005bd15ba629e08b786000003a4708e9190000c487d49a62be8897caa8512f95500000c05fc116f148088a7a404453ce02229e088785d5febbf5fba80000000c48bc4a6222de531116f33880b782da316910b28c5b40000c093ccd202de92d317f52c80b792d445fc11448a041102891400006045e92d317f38698b7a91445fd23202de515016f152488b7a92445bd5ea621e800b79b5405bc117f453c88a7a9e4453d043bc8460877908c000180bfa3f4453c2437b19d8dc8000000006245e88d215f47e88a7a414457c56a021e2292d116f238a5e110f29688b785c4b89312e25c4b00000c487c2fdeff5bdfdf7bfe0000624be6b2c8c22de0fffffe56fefffff80003027f07efdba776f5fbf7e0001811fa4b4c5fc17c72024f49080b7a47405bd23202de0f9ff3ee6fcff9ff00003021f05ffeff777f3ffdfe000181179c34c5bc30bb76cddb956edd80006247ea5d110f22e8887abd4c43d159a625e88a75114f16080b7a22970a4c442e14980003017f = true := by decide +kernel
  have h13 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 49 52 0x4919115f1098aa849fc4d4a021e689016f25688bf9a24043ca5a62fea49017f079f7cf2e7d73ef9e000181178a96445bccb222dea59116f48e80b79c34c5bce0202dea71110f0c1fbf76fdf3b7efc0001891fab74043c010f44440c000376fdf3f7e7c0001891fa2994c4bd1be0780d3740f01a000180bf90221e90d114f48a88af9138445fcce1a18453cce1a18453ca5a62fe289010f29698bfa95445bc3926e120f52a88b7996405bc418c62020f52a88b7930445fcd649b8443c17656025f138698b78603efdbbf7af5fbf0000c48fc3007addd6fcb6f5b80006245e88888a6d110f41368887a9b4443d130db4802e1369004000180bf905923a4348e9000000000c487ce42221e4711115f34088a78a4b4c5fc8d22021e2a49017f107efdfb73ef5cbf7e0001811f8718c4041ea51116f458452010f49698bfa94445bd02887a125f438888afab34043c110f15e8087a9a4443c116f4452a98a7c66654c58ccca9880003017f = true := by decide +kernel
  have h14 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 52 55 0x1242229e666666614845092799a97485bc22b49584ad05692000006243e1dfbf767dfaf7efc00003222f0bdeff236fb5fe56c00018937a91485fd4ba42dea5d216f0fffbff32ff77feec00019137a97485bc2fffdfcebfdfbffd0000604dea65215f52290bfa97485bc3fdf1fcbe3df7c7f80006049e445217f52e90b7911485fd4fa421ea7d210f53290af9194857c88a42fe181b8be3ffe717d7c0003026f0c023fd147f328ff600018127a9f4843d035272221f4085bd5ba627e8222000039fefafffd70000cc43d14aa627e1850d00002025420000c447d120ab8047d24a42be68d215f44480bf8924b4c5fc1faff5d6bfd7fae000006043e65d116f29698bfa96405bccba22de225d116f0d4a8849fc1ffe3fd7c7dff8ff8000604be0fdfbf6afde3f7efc0003023f49698bf9c5405bc30efffd7ffd9fffd80006249e280087997445bd14ea221e8275110f4412e88b7a5f49a824ae935040003017f = true := by decide +kernel
  have h15 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 55 57 0x49290a799999a1f4843c2ea6df5fbd4fbc000000624de6865215f52e90b7a194857d4ba42de49251c429ea65215f23290af8ae4cef7dd1b0d6fbe3000019137917485bc8ca42bea7d210f317eaa30371f5ffdce3ebe0000644dea5d216f52e90b7a0a529109fa8bd431887abd4c43c50262de2a9316f444b0d5147b55384200006223e8c1116f33333330bffbf67d7f7fe0000001893799a97485bc2b31f7063eccc7c000006049e1dfbf74fdfaf7efc00003222f0fefffe3fff3fffdc0001911fa91485fd4ba42dea5d216f0bf6ffe7bfe5ffff400018137a97485bc2ef7ff9cbfd7bfff0000604fe465215f22290bfa97485bce2a7bd7f73fb7afeffe0000c09bd48a42fea5d216f22290bfac35053cfa421ea7d210f23290afa194857c88a42fe1803d7cfb7671ebf80003027f14e980fffcdff4fdfdb80003226f53e9087a2954c4fc215f085bc313f14e98b7a8b94718a7a06143400008095080003111f = true := by decide +kernel
  have h16 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 57 60 0x64a429e612bffdcff5ef000000003126f099bfec7ff67f00000001891f9a1c4d7fbe657af7fc00000018937a194857d4ca42bea5d216f53290afa97485bd4ba42de11fbfd2f7fe7eff800003024f52e90b7a994857d4ba42de85d2d7ff3c9fadfef900000604de45d216f162981f5c6e596ebcf800003026f0843d4fa421ea8d214f57a9887aa34853c5ca629e6cd870c96be56800000c447cd3a229e61597eeaf75eb000000003121f33448e96213f448e96213f43290af8400a0010028014000000c487d4ba7bffd9bff7bfb7700000c89bd4ba42de1fdffeedffe7fff800003223f52e90b7a97485bc8fa421e1effee6fddefdedc00003026f53e9087a97485bc8ca42be181ffeefffe77ff800003223f0c07fb76fea7d6ec000019137a9f4843c4fa421e10afa22b94c53cd6a632a6e5139800001888f9999a294847c2bf86adff7d2d4000000624dea5d216f53290afa97485bd0fa421ea5d216f1568562dfffed7dbdfffec0000604dea5d216f22e90b7a994857c8ba42de1bfffd4fbfe7fb9e00003226f39290a7a97485bc301fe89b7a9f53340000644dea5d216f53e9087a22223957d69e804b38400003111f = true := by decide +kernel
  have h17 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 60 63 0x12dfa7adf5a0000000003026f39290a79a34853cc92a427e612850a042840a00000003122f13e9087a194857d4ca42bea65215f0baf56b57af5ebc0000018117843ff81bfe0bff0000000c08fc2de7cf9cfdd79f8000006049e87d210f43290afa494853c302b1dcfffd959800000604fea7d210f41e52ddf9936f8000006223e71d213f3333353e9087a194857d4ba42de865215f52e90b7802fea5d216f0af7fbf3fde7fff000001813785bbf1fbff73e3f800000c09bc2dfeed9fdd97fb8000006049e87d210f22e90b7a97485bc31ffeddffbdbdb800000644de2dd300b8d05ce82674000006447e865215f52e90b7a23651e67849b6a000003111f48e909f99984a042810a10280000000c48bd0fa421e87d210f30a7fadc7f5f1feb8000018127847ffef3fcfbffec00000c09bd4ba42de47d210f53e90879194857d4ba42de2c52dfaf7debbd5ffe00000604de45d216f22e90b7a494853d4ba42dea65215f160981bc9cfbfe79b9000003226f374980bf2acff4f5fb000003027f57a9887a0eb4b8b24ac19f000003111f = true := by decide +kernel
  have h18 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 63 71 0x615e7c9acf927800000003024f0bf7bf73fff7600000001813784b162c18b12200000000c08bc521a98847c2f5d9fcfb3dd800000006049e28d214f7cebfdfebdf000000006223e1376fe6bbee0000000003126f0bfbbf75fff77000000018137877cf9fbf7ebd80000000c88bc2fceffdbdfdf400000006049e47d210f54a909fbf76fefedefa00000003111f19290a798b34bfdb5f6bff7680000001813791f4843c248112044891200000006045ea7d210f44a909fa25484fdedbff5fed7c80000001888f9a94847c38e96223f43e908784fe29fb7f63f40000000c09fd12a427e87d210f0c57dfebf77fef7d00000001888f9c94853d14a423e1c74b111fa1f4843c5ca5bfbd99ff7bfb0000000c09bd12a427e87d210f44a909fbfc7eeffdefa40000003111f39290a79a274047c2de4ef0f795bc80000006043ea7d210f14a909faa5484fd1efbff5fed7ce0000001888f998b84fbf9fd7ff77bf0000001913789f4843c5725f7edfbf3fbbf4000000c09fc27fb5edf6bdfec0000006049e891d2c427e18ffbdcfbfedfb0000003226f44690a7a1f4843c30376fdfbf5e7c0000006445e8e5314f43fe7edfb9d8560000006223e666830d4c423e2dd2f7caf1fded9dc000000604de865215f43e9087a194857c2fa6bd17e99f4d0000006043e6b92dd7af9ddb8fdf000000604dea7d210f43e90878b3480eee747ff5dcc0000018137a7757cef5aebf8000003111f = true := by decide +kernel
  have h19 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,54),(2,38)] 0 71 77 0x452908f9494853d24a429eff5ffbff78000000000c447d23a427e925214f29290a7a494853c4a62029e901011f29290a79bf5d6dfde8000000003111f49290a78a4353108f8ab4f7bfb77fef600000000191379849122408912000000000c08bc202401000900000000006243eb9dffbff73000000000c447c214f44690a799234853c91a429e231d2c427ededfe3ff7b800000000c447d23a427e61c74b111f856bbbeb7779c00000000c093c3b77efdfbd5e000000006445e18bff6effded000000003226f77effdff1da000000006223e890d4c43709b84dc0000000000c487c2db6f35eff4800000000624de68d214f14a909f802fe6895213f49290a7a5f7feefced800000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,54),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h10) (Cheap.HC.of h11)) (Cheap.HC.app (Cheap.HC.of h12) (Cheap.HC.app (Cheap.HC.of h13) (Cheap.HC.of h14)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h15) (Cheap.HC.of h16)) (Cheap.HC.app (Cheap.HC.of h17) (Cheap.HC.app (Cheap.HC.of h18) (Cheap.HC.of h19)))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,54),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed54 : checkOwnerSeed 39 54 = true :=
  Free.cover_seed r39 (by decide) top54

set_option maxHeartbeats 0 in
abbrev top55 : Free.Cover 39 (Cert.seedSt 39 55) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,55),(2,38)] 0 0 26 0x2954c4fd14aa427ea81210f52a989f8002014040080100000320003f86b75efed700006243e6a81210f52a909fa954c4fd5ea621e10b7842de18b7842de18b79154c4fd502421e10af842de810b78000000100200000000320000d1dc7d8b45d00006243ea81210f23280a7a3d4c43c316f52a909fabd4c43d14aa627e0000000020040080000c80007eefc33b7e4c0001890f8627ea55313f55c80bfab8404fd55a02fe10878a34c5bd4aa627ea55313f0000000000a00420000640000f7bef28bb380000c487c313f084fc313f084fc00000a0380d00800001900003c9f8ee5be600003121f538809f842deb4c44000077bcebdf8ae0000c487c522429e29d316f57298a78a04843d502023ea55313f114e98b7a954c4fd4aa627ea55213f52a989f800000060000500800032000003707d8f15a00006243e10bf9194053d5c2021e269215f0c53c00000080200090000019000005afbaf7ecc80003121f52a989f862fea55313f52a909fa934c53c0000000310608c000019000001ff94f2e8300003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,55),(2,38)] 0 26 32 0x33344890a799a95484fd4aa427e100ffdde7befdbfc80003026f22490bf8602ebf7bef9d7ff60000c09bd0216f4011b9b777dab75f00006223ea91214f353490af9aa44853cd21a62bea81210f52a909f99a4857ca1a62be1bd37011fa434c57d502421ea69215f52a909fa434c57c48403ffebfff2b7ffc000198bfa9a4857c89242feaf5310f52a989fa221b14453c0361ab198312a580001888f8427e6109faa04843d4aa600ff73ffbbfddde0000c88fd4aa427ea59010f30847c016f22290a7912485fcccaa627e8281210f40047d97e552e6dd00006223e66a55313f57a98879a954c4fd4aa627e629d310f000001000000048000064003df57aeadef2e0000c487d5ea621e66a81210f57a988791a4857c54a02fe445214f57a9887abd4c43d4aa627ea55313f4452a989f800000000001000000032000cfbbf7161b8700006243e610afabd4c43c215f0857d4aa627ea55313f085fc0000080a0140080000190003fcd8aec7eea80003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,55),(2,38)] 0 32 37 0x666a61216f29490a7aa04843cc9242fe11e7cf1e79e3cf9e00003021f22290a7860fb9732efa52e640000c89bd0216f52a989f9914453cfc7ec7f5f4bdd6c0001888f9840204001020400000000c08bd102421e66661216f32490bf91a4857ccc242de661216f22490bf998485bd4aa427e449217f53490af86908c449e90d315f52a989f8a04843c213f0bdbdaeb1ca07cf00006223e881210f34409087998485bd4c242dea81210f0c35ff6dffe37edfc0001913799a4857d16415884fd4c242de449217f33090b7a0c55718371f5ffdee3ebf80003226f452a909fa042fe1f8ee27afa1f5ba0000c447ccccd4aa427ea61216f53490af9204843c210f52a909fa3d4c43d4aa627e8a55313f4035fb9df3de5d9300006223e661087a95484fc57202fe469215f0c05f9afcd760bf340001910fa06a8ec443e18000fdfcf6fbf9f80003226f52a989f8421e108781cfbdfbb6f3e8980003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,55),(2,38)] 0 37 42 0x1999998485bd49242fe661216f09e7efacfdb79fbec00018127a9a4857c89242fe180f35d1e62e3cd780003024f48698af9bc4453d2ff36edf437bbf6c0001888f999999998485bc2d496a0b525a92d400006243e669215f22a982fffd7ffab7ff580003223f452a909f98627e88bb9ef7fccbdfa8a0000c447cccccccd242be661216f0aba3f8afd647f35800018137992485fd502421e661216f316ac2017f0961aaa0d5406aac00001811f99a4857ccc242de449217f52a909fa95484fcdea621e10b79aa4c5bcca2229f7b9e22ea535e6bc0000c447cd242427e921213f490909f991a4857d4c242de481210f53090b799a4857c8d242bea61216f53490afa1aa4c5bcd0262de8a55313f32488a7bee6f5eda837fc200003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,55),(2,38)] 0 42 47 0x1924a4910a799a92485fd4c242de669215f22490bfa9a4857d4d242be449217f52a909fa9a4857d4aa427e810bfa95484feef3fe4f4772df700001888f999999a4857c292d492a43525a9200006243ea61216f53490af99a4857c2806a124f0c05bf2dfa433e5bc00019137998485bd4aa627e889fb9ef7dc995b79a0000c447cccccccc242de681210f0efff2c77df7e5ce8000191379a04843ccc242de143870c1c3870e1c00003022f3409087998485bd4c242de449217f3409087a2954c4fd14aa427ea55313f57298a7a7ecae1b83ec78ad00003111f3333308fe3d0fc6a3f800000018127999a04843d49242fe681210f33090b79a04843cdea621e655313f44f21fab5f35efd9b00006223e66666a81210f3459056213f340908799a4857c89242fea55307ffbbffddefeef00006447e661216f33090b7abd4c43d4aa627ea55213f4452e88a7a56fddff84f2e8380003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,55),(2,38)] 0 47 52 0x1851904249e6a61216f52490bf91a4857d502421e481210f53090b7912485fd4c242dea69215f452a989f842ffff2ff362bb1ffaa0000c447cccd4c242dea49217f52490bfa98485bcd02421ea61216f23490af912485fd4c242dea69215f52a909fa5deff826b675fef80003111f3333490909f999a04843cd02421ea81210f459056213f53090b7a92485fc902421e281210f23490af912485fd4aa427e455213f5409087842bea55213f4452a909f9f2a68e63ec5a2e80003111f3352490bf85ebf3f56e7bafcfe0000c093d502421e449217f22490bf912485fd4d242bea55213f14e9887a27eeffddb8676fe980003111f33333340908799a4857c1ffeadbf959ffab700006049e449217f329446214f33490af9a04843c210f5409087a954c4fd5ea621e1800024f936c9be480003121f452a989ff8afbdedbca2ece00003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,55),(2,38)] 0 52 58 0x33490909fa9a4857c3ffdfebb77dbff740000644de469215f0c1ff6affdf7addf0000191378421e81aa3b110fa98485bd4aa627fbfbed7eedbcfa380000c447cccd4d242be668b20ac427ea61216f49698ebbf9163475dfc00003127f22490bf9c54c19d7cf79f3affe800018137a042de9fe3726eefb5eebc0000c447cccd242427e6921213f4409087a2c82b109f9204843cc8d242be449217f22490bf912485fcc89242fe8281210f46ec7d97e552f6dd00006223e66666a61216f53090b79912485fd502421e6a55313f452a989ffb8f7d5ebab7fcb80003111f33333490909f858f1e3478f1e38000000c48bccd49242fe481210f23490af91a4857c89242fea55213f52a909fa95484fd21a62bea55313f4452a989fa9667d9fb8b0fc380003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,55),(2,38)] 0 58 77 0x929214f384b2111f33490909fdfeffdffbc8000000003111f490909f9244853cf7f7fe7fdf6000000001888f99c259088f999ca4853fdf7feffdf5800000001888f999fdeffdffbef000000003111f0df377efdfb7600000001911799feeffdffbef400000003111f329880a7a48484fd242427e921213f4409087ff6ff1fdbef600000003111f454908fa48484fcffd7feffdf7b80000001888faa04843d242427e109fffcffdffbef780000003111f490909f8a44853d6218447d242427e6915415f409087aa04843d502421e77f9ff7fefb1f8000000c447ccd242427e22d58402fe6921213f084fc213fbfd7bbfd3def60000006223e6869215f3490909faa04843c922429fffb6f7fef2dfe000000c447cd242427e921213f23490af91a4857d242427e921213f49490a7a9a4857ff737ef7dc5bfe000001888f999a98485bd242427e11e6c71679a3cd8000003021f53090b7860ff977fefbd6e800000c89bd3fc7ae7fdf6bdf000001888f9a294453d0642b884fd4c242de469215f23490afa48484fcd4c242de109fa98485bc313f1409087f5efbdf5aef13e000003111f34409087a204843d4c242dea61216f53090b785ffbb767bfb77fc00000c09bd4d242be17f77ddeefefddf800003024f53090b7a98485bd4aa60fff57ffebdff400000c88fd2ff5cc4f5f6bff400001888f9999a98485bd4d242bea61216f0843d4aa427e8af5310f52a989ff9afedefbef2ecc00003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,55),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,55),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed55 : checkOwnerSeed 39 55 = true :=
  Free.cover_seed r39 (by decide) top55

set_option maxHeartbeats 0 in
abbrev top56 : Free.Cover 39 (Cert.seedSt 39 56) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,56),(2,38)] 0 0 27 0x14aa627ea6d215f52690bfa974043ca02029ea65216f27a9887abd4c43c217f000000000180000000064001fe6d9f83fb740000c487c216f085bd5ea621e2f5310f5429087a93485fd5ea621ea9d213f0007f5fcfdd7a9e00006223ea85210f12690bfabd4c43d5ea621ea85210f566809fa1b4857c55a423eaf5310f0c00035f9af4d7c680001910f8000201400000000000320003a592fdd4f3e00006243eaf5310f14290878a14843d4ca42de6285210f1429087ab3404fd5ea621e10bfa0000a0140000000000032000084d6addefb800006243e800878027e2ad316f14e9887913485fc50a621e295214f0000000200400800000640001efd9f137e380000c487d4ca42dea69014f56a80a79324053d5ba627eadd313f1429087913485fc000198033040080000190000087f18e5d8300003121f14290878021eadd010f53690af8a14c5bd53a427e00000002004c0800000c80000dfdaf744e580001890fa9b4857d5ca629eae5314f000001011020040000064000021fddbbff540000c487c50a421ea4d314f22698a7a934c53c00000c0c0080100000190000025c7eaff5e00003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,56),(2,38)] 0 27 31 0xccca1a62be4ad211f0df1c808fd21a62be90d315f156908f8ab4847cd2262de82ad211f00b777dcf8d99be00006223e666690d315f52690bfa99485bd50a421ea65216f0df1c808fc90a421e18037fbffbeef77f00003026f556e56313f0034e2dadddefbe00006223e665216f457a9887aa14843cc9a629e285210f57a9887aa14843c017f005fc89a42fea85210f22690bf842de18000d8ff78fdb9f00003126f001004000000000000064005a05bdaabcd7c0000c487d49a42fea59010f0857c215f53290b7a89000f7bffbeefdf700003310f0857d4ca42de10afab94c53c00040000100200000019000f7bf74ccd9cd00003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,56),(2,38)] 0 31 34 0x66108798421e1087a99485bc3077ff5fdfcefebe0000644de1087869cb4447e10878421e10878421e62ad211f0843d0da2229eae5314f407aca19aed4cdb800006223e895214f3353290b7a99485bd4ca42de459213f22490a7869cb4447e44d217f53290b789a72d109fa3d4c43d5ea621e8665316f403b2f7eef8c331a00006223e662853002507acc80b00000006441e6885210f44290878a54853cd4ca42dea6d215f14a90a79454c03fe9fffd7edbf000019137a454c02fecdbfd5edbb0000191378603ffe9e71bf7dbc0000c89bc301ffd6ffbdfbbde0000604dea6d215f53290b78401f9cfbf3bf7e740000c093d4ca42dea6d215f09221809fc562168043c017f23690af913485fd4ca42dea6d215f22690bf8603d3efdffba7df80000c09bd4da42bea85210f48698afa208a44718b7a200020001068875100003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,56),(2,38)] 0 34 40 0x66925213f33290b7993485fccca42de64d217f23690afa99485bc32fd7d7fc59afbfe0000604de44d217f23690af99b4857d4b2427e44d217f54088b7eddfd27968ee7df00003111f333309eebbd5bfd17400000018137a4b4853ccca42de485210f23690af913485fcc92229ea85210f52488a78a14843d0114f2d3bf7f6ecdfc1c00006223e666495214f33290b7a49405fc90a421e44d217f22690bfaa14843d4ca42de1ab3d110faa14843c215f52690bfa221934c53ceeef9fb3f0688700001888f99999485bccca42de44d217f22690bf9913485fcdea621e18000facf9ed9f1f00003124f436c88a78f9ffbbb7e4dedc00003111f34429087999a99485bd49a42fe64d217f53290b7a99485bd4da42be26d215f0d2928893c55a423e90d315f57a988786d3d9cf76e07df00003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,56),(2,38)] 0 40 45 0xcccccca42de685210f33290b799bf331240000800090001000031b7f3f6fe7cdfcfc00006069e685210f0836df96fdb76dbf00001890fa2994453ffe9f43f9b77feb80001888f99a214843ccd10a421e6685210f342908784d39fca737b4e7f40000c093cd0a421e685210f3429087913485fcd0a421e665216f3429087a1bd4c43f74b612e2f57faf80001888fa4b4853cccc3929e223f0b4fc6c9f8553f00000018127999b4857ccda42be485210f22690bf913485fc89a42fe685210f3429087999485bc89a42fe10af9a84c5bd14ca42de6f5114f54e909fa16ddbbde684cc0e00003111f333442908799999485bccca42dea65216f53290b7999485bccccca42de6f5310f1429087a671ef2bc76e7ed700003111f33354290879214843cc89a42fe685210f33290b7999485bd21a62be665216f44432a88a7f7cdfbfb3a6ab8e00003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,56),(2,38)] 0 45 49 0x19999d4453ccccccca42dea65216f33690af9a14843d4ca42de1fffef9cbfefdf3b00003226f33429087913485fd4ca42dea85210f1429087842fea4d314f5b8a84d6addefb800006223e66666685210f33690af82dfefabf5bbdf77c0000c09bccda42be44d217f22690bf860bff8dd7fb3bafc0000c483c89a42fe82b9316f414a90a7d5cffbf47c4df8e00003111f3344929e213f333290b7a93485fccca42de685210f33290b7999485bccda42be665216f3429087999485bc89a42fe66d114f4df3fc77431dcfae00006223e1c94f111f98a14843cd0a421e685210f3429087869494449e685210f22690bf9ab4847d49a42fea65216f453488a7a57ddfbfb5ee89cb00003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,56),(2,38)] 0 49 54 0xcccd4ca42de885210f53290b7a214843d49a42fea6d215f52690bf9214843c89a42fe1152a502952a54a900003022f22690bfaa14843c89a42fe10b7860000cdbdfbe99740000c89bf76b40b7b557baf80001888f99999a93485fc219c8c646703391800006243ea65216f43690afa99485bd4ca42de183fffb39c6eff6f00003226f43690afa299485bd4ca42de29d316f57298a7ddcf7bb74ccd9cd00003111f33352690bfa99485bd4da42be44d217f53690af913485fd4ca42de88af5310f085fd1fe7fc8f9f67d6e00001888f9999a99485bd4ca42de46d215f53690af913485fd49a42fe8af5310f54e909fdf5bfaee7eebd4f00003111f30abe75dbafd57c0000001890f99a99485bc49a42fea65216f53290b791b4857d49a42fea6d215f22690bfa1b4857c55a423ea65216f0c00035f9af4d7e680001910fbfd7d2c17eea7df00003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,56),(2,38)] 0 54 61 0x19214843ccd5ba627fff7eefedfbbff400000c447d10a421e6a65216f23290b78a54853d4da42be26d215f14a90a7abd4c43ffededffbb70fec00001888f999a214843d4ca42dea65216f52e9ffbfeafefe7ff5c00003226f0bfbfb5f7f77efee0000181279214843ccc34e5a223f456908faa14843d17ef6176bf733ee00001888f999a14843ccd4ca42dea65216f53290b7913485fd25a429e1a72d111f913485fc89a42fea65216f54a90a7a934c53d49a629e829d310f4afb2e7eef8c331800006223e66666a65216f22690bf847bf7e7f4f3efffc0000c09bd4da42bea65216f1429087a99485bd4aa627e826d215fafb773dcf8db9be00006223e134d9e2cf366000000003121f3333353290b7a93485fd4ca42dea85210f53290b7989044248080022124000032f57b65aefdabdb60000604fea65216f0c27bfd3fac77ff7800018137aab72b189ff3da706d6eeffdf00003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,56),(2,38)] 0 61 77 0x1a4b4853e1ad8447cce1ad8447c3dfbff76ffd000000000644de70d6c223e62dd016f3efbff7defdc000000006223e667ef7feffdfb800000000c447cd13a427e61c557110fa214843eaeffdffbf7400000001888f87253c447e285210f542908785fbe36ffc6bf00000000c093cef6efdffbf7600000001888f9a2b4847c2460ac0c0591800000006249e8ad211ffebff5fefddc00000006223e6885210f4429087a2494f109fa214843cffcf757fbf7780000001888fa4b4853c2dbb3f37e7d6f00000006049e485210f54290879bfddfbff7ecf80000003111f3344290879ffcffbff5eefc0000003111f33542908798a14843cffe2fdffbf37f0000001888f84ed43cdaa7bb40000000c093c8da42be86d215f43690afa1b4857ffedfdfdbd77f8000001888f99a2494f109fa99485bd4ca42dea65216f23690afa99485bc2dbb2d5b6edb760000006043ea85210f5429087ffd0e1ef7eebf8000003111f083fc1de0ff0000000001890f9847d2baffcfa5e0000000c09bd4ca42de46d215f23690af9abd4c43d50a421e285210f3fb9f7feeddfc0000006223e666661335d0137919485bd50a421ea65216f54290878a7484fd50a421e10b7a1dcf7bfd6ecf34000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,56),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,56),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed56 : checkOwnerSeed 39 56 = true :=
  Free.cover_seed r39 (by decide) top56

set_option maxHeartbeats 0 in
abbrev top57 : Free.Cover 39 (Cert.seedSt 39 57) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,57),(2,38)] 0 0 27 0x149a629e10b7842de10b7842deb01010f22690a7842de10b79800100200400000000032000deebc25b5d7c00006243e66a89210f5449087abe405fc89a629ead1013f52690a7842de1ac3f110f800336eefe5ee3e00003111f0853d49a629e289210f23680a7934404fc3505e223f1449087a9a485bd0000080300602800000190001a3b8fe168ba00003121f150909fa964043c8c2029e2a9017f0d61f8887c010f22890bf8a24843d49a629e0002000010016000000c80003bff2965d0700001890f8629ea4d314f53490b7a0021e44d314f0000040a81520800000640001954af913eb80000c487c313f14e98b798a74c5bcd49a629eadd313f0000000800001000000640000d5ebbb7fc980000c487c317f22698a789134c53c0000240c0108210000190000127e3e96fb800003121f0c53c52262fe2ae1017f085bc0000280d010820000019000002ea5e5e6bc00003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,57),(2,38)] 0 27 32 0xd4a242fe2c1017f24490878423e44d214f22e909f914485fc562423e2b1211f57a9887a934c53d592229e02ffddf86367e980000c447cccc214f52690a79434c57c89a429e90d017f22698a78600ff5b5feb6bfd80000c093c89a429e289210f56e989f801b76fa3edcfb600003111f344490878429e10a78a24843c3007fedff5dfedbc0000644dea4d314f52698a7a434c57c89a629e90d315f44085fc007713d7f2fadd00001888f99aa24843c89a629e10af842be224007fdfbfebdef780000c84fc89a629e10af842bea4d314f52690a780000000000c0100000320033eefdc58761c00006243ea4d214f0c006eaf7773badd00001810fa944043c3001aefd7fcbfb5c00006043e1ac3f110fa934c53c00000010300480000019000ff7bcd8df49e00003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,57),(2,38)] 0 32 36 0x610a799934853cc9a429ea51217f32690a79224843c912421e64d214f22690a7a9a485bd5b2229e810bf8f2ff362be1ffaa00003111f3333353490b78421e8f530cca0f59941eb3000006441e10878421e187bff767fe6feec00003226f0843c8a242fe10878421e10878421e1801af05334e0a6600003220f0843c210f52890bfa934c53c210f406570dc1fc1c56800006223e8a1213f0853d4d242de6871215f53490b7aa24843c89a429e44d214f53490b79134853d4e242be818000d666f23799a00003121f37a9887ab44453d0314f0737af6d45afe1000006223e66100040010204000000003122f30853c303edeffef5f740000006447e6a69216f314490878429ea69216f0853d49a429e2aa0bc427ea4d214f53890af99c4857d49a429ea4d214f53890af86fcec047ea71215f144908791c4857c2027faffffcf77fc0000604de44d214f26c980dfe6dbfcdb7fa00003024f158908fa434c57cce242bea4d314f13890afa2222000000483c1849000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,57),(2,38)] 0 36 41 0x33333490b794c4853d512421e651217f0b4a3a11d286947400001890f9134853d0642e8c5bffba97d2dfff00001813fa434c57c216f44fc7ec7f5f4bdd6c00006223e66931214f349890a7a224843c22204010208810440000628884444222211100000c0cfc2efc66df8c9bf19c00006049e489210f353890af914485fc8a242fe664d314f34490878a24843c217fbb1f65f958bdb7400006223e6666669216f09ddeeaf7773bbdd00001810f99c4857c8a242fe44d214f0c7fefbff7d2fbef00001911fa2199a485bd0c9a629eee7bdff3297ea280000c447cccccccd242de64d214f33890af9224843c8a242fe10feb31effe9673c00003026f0843d512421e64d214f36e88a7a2206bf73be7a8bb2600003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,57),(2,38)] 0 41 46 0x1262429e66a51217f53490b799c4857cd12421e671215f22890bf9134853c89a429e44d314f33488a7a2779ff27e3e96fb800003111f333333890afa4c4853c2bff5cdad7debbb00000624de689210f54490879a24843c2bff5cda57debbb40000624de13fffd7febcfffee00003027f244908799a485bc8a242fe689210f48698af9a24843c216f44f73c45d43cbcd7800006223e66666931214f33890af87bfeddfcb7bdbbf80000c89bccd242de2b531ffeaf9e3dbd5f00000624de1087a934c53cd3a62de81a82f111fa9a485bd49a629e9cfbdfbb6b3e8980000c447cccd242de531214f32890bfa94485fd4a242fe669216f33490b784eef757bbb9ddee80000c087ccd242de1effff7ffe2fffde00003223f3449087aa24843ccd242dea4d314f4ff7f0da589bdf7800006223e66666531214f3353490b7994485fc912421e669216f22890bf862dea89210f32698a7a643f56bee6dfb3600003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,57),(2,38)] 0 46 51 0x199a4c4853ccd512421e17ffbf6e4fef7fde00003026f22690a7861f7f5b8c3a7eb780000c89bd49a429e10b786b0fc443ff8dcdbbbf97baf80000c447ccd12528884fccd262429e931214f1449087853ee7c7dcf8fb9f80000c493d4d242dea51217f24490879a24843cce242be451217f22890bf86a0bc447ea89210f453490b7a0a24843d3e54d1d87f0b45d00001888f99999a24843cc232aa89554caaa6400006247e489210f33890af914485fc8a242fe10fe1770bf85fc2e00003121f53490b7914485fd1149a629ea4d314f1449087a15bf77fa52cba0e00003111f39890a79999a4c4853cccca62429e669216f34490879a24843c3ffeeeff9ddffbbc00006049e17773b39dd4eee7600003121f22890bf86266bc144d3029980000c883cd12421e998d40bf3d35fef80000c447cccccccd242de689210f3449087914485fccd9a623e289210f52698a7ee3df57aeedff2e00003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,57),(2,38)] 0 51 56 0x666731214f52890bfa9a485bc2fdeb6bbd6df7adc00006049ea71215f22890bf8617bf57ef2b7eef80000c09bc89a429e289210f0c4fffcdba7d1f6efdb00001888fa224843ccd12421e731214f29890a79a24843d4e242be15ddf72bbee777de00003024f53490b7a9a485bc30ecc6dd98dbb31c00006049ea69216f44085fffc7713d7f2fadd00001888f9999a4c4853c2908a124f3322890bfa9c4857d4e242bea693fffdcebff5fb9f40000644de44d214f22690a7914485fc89a429e8289210f57a9887a934c53d2ccfbbf7161f8700001888f999a4c4853cc8a242fe0f7fd75beeefafbe00003026f53490b7aa24843d149a429e8a220005def7fbbfef80000cc43d6dfbbde776fc5f00001888f999a4c4853d22a82be89210f53490b79224843c8a242fea69216f23890af87d3be9d74eba77d00000c887c89a429ea69216f22890bf9d7bef75e12dafbe00003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,57),(2,38)] 0 56 65 0x6931214f349890a7a224843d125288b1fdf8fffc7ff8000001811f94c4853cd4e242be6add313fbf1765fd7dbfa0000006223e66a71215f49890a78a24843d4e242be289210f0853fdde7bdf7f4dfc000001888f99aa24843cc8d242dea69216f37b7deffdddbff0000006223e6666931214f53890afa9a485bc210f54490878429e18003277d3ae9d6000003221f4cd7eef7dfd9764000006223e731214f29890a79cc4853ce62429e489210f24490879cc4853d4d242dea71215f0c53d3fdfd9b95f4ffd000001888f999a9a485bca62429e17fa797d3dee9ef800003023f53490b7aa24843c214f544908786006b414cd3829800000c883c314f0c53ff97c3f97f2f7d800001888f99a74453ce62429ea69216f353890afa9a485bd512421e731214f39890a7a9a485bce62429ea71215f0853d0214f40c53fdcde3db516ff8400001888f99a94485fc2ffefc7fdf9ffbf400006049e489210f53490b7914485fd4d242de451217f53890af914485fd5ea621ea4d314f15498b7fbbff37e18dbfa600003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,57),(2,38)] 0 65 77 0xcd252427efeffdffbe8000000000c447cce22e8447d142427e531214f3df7fe7fdfd8000000006223e6531214f450909ff7bff7fefec000000003111f0810200081020000000018117a4c4853cc214fe77feffdfda000000006223e6667b6ffdffbfb600000000c447d262429e667daffdffbfb700000000c447cc27efeeff2fdfc0000000604de610a7ff3ff7fafede00000003111f30ffddbbff7f7b0000000191378429efeffdffbfb7c0000000c447ccd112421e668a1213fbf3beffdfd9f00000006223e6731214f244908798629ff6bfdffbfb7e0000000c447ccd112421e17ff7e3ecfeffc0000003026f43890affeb7f3fefedfe0000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,57),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,57),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed57 : checkOwnerSeed 39 57 = true :=
  Free.cover_seed r39 (by decide) top57

set_option maxHeartbeats 0 in
abbrev top58 : Free.Cover 39 (Cert.seedSt 39 58) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,58),(2,38)] 0 0 28 0x10b791c4053c216f5828087915485fc35a82221f085bcc00100008400020000019000deefca4b7d3c00003121f5469087abd4c43d14aa02fe4e5314f005bc3000190ae91214d000006241eae5314f000006000000000000064001fb317f2ff9700000c487c310f47a9887a9f404fd4f2027e469014f276809f99394c53c51a421eae5314f000016000000010000064000d13e5bab7d500000c487c316f152909f91d4053c8e2029e4e5314f52880878b5404fd4aa42fe82a5213f152909f8000000000200000000320003dbb33d3e87800006243ea55217f146908791a4053c016f0c5bd5e2021e4dd014f27298a7abd4c43d5ea621e28d210f14690878000004008200400000320001df5a4c03e3800006243eae5314f27880a7ab8404fd5ca629e0000000841002000000c8000377ef25fdb600001890f8a34843c017f56e989fab74c4fc0000180c00b00800001900002cec7ea9f6400003121f14898b79394c53d582027e28d210f085bc0000109022004800001900000de4fabcd6800003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,58),(2,38)] 0 28 33 0xc56a423e915016f53690b7915485fc56a423e1087a9b485bd51a421eae5314f15a908fa2b34c47c30001cbee5d72f3800006443e2b5211f1529887817faffcf69240c00003111f3152909f8a74853cd4da42dea6d216f52a80bfa44405fc301bbdffd3d73ff80000604dea75215f15a908f842beaf5310f4009dcfe9fd52ed800006223e66a6d216f53690b7a434c57d4aa42fe4e5314f48698af9394c53ca02027e90d315f48698af8601ffaf8ef2fb5f00000c89bc210f27298a7a434c57cd002e625a3f4c7b600001888f842be10af842be50d315f0857c215f0857c8c2027e90d315f0c01ff6ffaf7f2de000019137842be10b7a0a34843c215f007bcefb0d7c23800006223e875215f0800ff7f5ff7e9fe000018127915485fc54262de4e5314f15098b7abd4c43d5ca629e8f5310f15098b7ab94c53c00200400000000000019001baf69fabe16c00003121f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,58),(2,38)] 0 33 36 0x33330843c210f0843c210f30843d4da42dea55217f0843c210f0843c210f53690b78607dfbf7ef96bf700000c88bd4aa42fe8810878c4a07e5ee89f4c00003111f315a9877fedff5eee00000003226f3353a90af9234843c8a01e804fc8ea42be455217f230909f9144853c8aa42feae5314f57a98878a34843cd6a62de66d216f4066fdef3895dc2800006223e661836e0fffeed400000003026f333353a90afa9b485bcc53a429e1a7291127a9d4857c207afd3f5fc6ebf800006049ea75215f53a90af860ff7bf37fbcf7e00000c09bc307fb9f6ffde73e80000644dea6d216f0c0f7f7deff7bdfe00001812791d4857c8ea42be102ff4bdfea73fd400003024f23a90af860f3fbefffa5ffd00000c09bc2037f9d6ff5adfe800006049e180b162c58a062c400003222f15a908f84010620a0c8141900000c093d21a62beaf5310f456698003ccdee6f737800003121f5469087a2000a00a06a8094400003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,58),(2,38)] 0 36 42 0x3333332a90bf99b485bc26ffb5fdbecdff6800006043e17b3f6f67e6ecfdc00003024f0c699b6d3335a66e000018127915485fc215f437888a7fc6ee5fde6bd76c00003111f30857d23ad8847d11a421e661282404120a0900000003123f332a90bfaa34843c3ffeddbfbf5dbbf80000644de66d216f33690b7999d4857c8aa42fe66d216f0843c56a423e88bc3d83d1ea6edf00000c447ccc214f3333a90af9234843ccea42be651214f22a90bfaa34843cca2429e675215f0c00fd7ff7e3f8fe0000191379944453cdca629e9ccf7bdf670d6dc00000c447cccccd4ea42bea75215f33690b784fddfb7f7f9bfef00000c09bd51a421e1087915485fd51a421e6e1114f57298a78aa4c5bc4bcf7beff0bb3600001888f9866ddfbf7ef8f80000000c88bd51a421ea6d216f53a90afa95485fd4aa42fea55017f53690b7a9b485bd4ea42bea6d216f0c2ffb7fff54f6fe000019137a9b485bd4ea42bea6d216f457a98878f7fc6e47c09f5c00003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,58),(2,38)] 0 42 47 0x1a234843cd1a421e66d216f52a90bf9a34843ccda42de66d216f0cffee7df7f5dcfa000019137915485fcd1a421e455217f556e56313f4defed9d8fd53ed800006223e666668d210f333469087a9b485bccda42dea6d216f32a90bf9a34843cd1a421e68d210f34690878403ffb5f9f3f7eb00000c49bcd1a421e10b7abd4c43d3a3706f23d5e6b600001888f9999b485bccda42dea55217f53a90afa8c54100bf83fbbfbf76fbeeff00000c093ccda42de451214f33690b7861bf09f86f837e100000c487c210f33690b7aa34843cdca629e8a55217f437e88a7ab94c53fbbef7a8da0b03a00001888f9a74853d0ea42be66d216f33690b7999b485bd4da42de66d216f0b9f3c79e6c73e7800001810f915485fc8aa42fe455217f37298a786000fb7f77befce00000c483d5ca629ffd8cbf972aff9e00000c447ccccccd51a421e455217f22a90bf9144853ccd1a421e6e5314f0c001f6dff67fb3e00001890fa117feff9ccbf67400003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,58),(2,38)] 0 47 52 0x3334e90a79a95485fd4da42dea6d216f53690b784dff6bf37f9bfed00000c087c8a2429ea75215f0c00173ee6f3af3c000018937ab94c53fe37f662fe5ffae00001888f99274853ccccccccda42dea55217f0bf7dc276fe7b9ce000018937a9b485bccea42be48d210f22a90bfa9b485bd51a421e6455217f53690b78a34843d5ca629e8a16d13a5bab7d500000c447ccccd4ea42bea75215f53690b784f8fc04de17ba7add1dee9ef400003123f53a90af91d4857c33feddfcb7d5bbf80000644de1087a95485fd14da42dea6d216f4c6fbdba33d3e87800006223e66666668d210f0a19d8493cd1a421e66d216f06952a548952a54a000018117849ff4bfa7793fe900000c487c8aa42fea8d210f54690879a84c5bd12737d6a4e75ff2c00001888f99859aeebdf733dc0000000c49bccda42de68d210f3469087a9b485bcd1a421ea6d216f38488a7a5f3deefde4bfb7c00003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,58),(2,38)] 0 52 57 0x19a234843cd3a429e6a6d216f53690b784dff6afb7f9bfed00000c087c8aa42fe18ff5e36f9eabe6c00003126f53a90af8ad4847c215f57a9887a7d4ee3f4feab76c00003111f33353690b7a9b485bd4da42dea55217f546908785ffff36dffbfefd00000c09bc2ef7f5bfbdddefe800006043ea6d216f23a90af867ccfb667da33ef00000c88fc210f15a908fa9b485bcd3fae625a3f4cfb600001888f9999a74853ccd3a429e20a79d4857d4ea42bea6d216f53690b791d4857c8aa42fea6d216f0d498888fc300ffd9febdfdb780000644de90d315f57298a7842de828d210f57a9887cb3de67d86be11c00003111f3334e90a799d4857d4da42dea6d216f53a90afa9b485bd4ea42be187bfaf7efe6f5fc00003226f52a90bfa9b485bd03000198f7351ee6800006049e8f5efade77abc5d00000c447cccd1a421e6a6d216f0bfe7f7dcff7f9fe000018127a9b485bc8aa42fe455217f22a90bf915485fc34e52224f22a90bf9a737deebca4b7f3c00003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,58),(2,38)] 0 57 65 0x6689d214f353690b79234843c8ea42be46d216f53a90af8a9484fc30007d67eb1f500000006443fccefbdf67af6c000000c447ccd1a421e6892d4c427e49d214f23a90af91b485bc8da42de1b44110879a53750b368000003136f5469087842de6fcf39ef6fafe4000000c447ccd4ea42bea75215f2469087aa34843d4da42deadd313ff6f1dffbfd7ee8000006223e61fb776fdfbe7e00000003222f4469087a9b485bc8ea42bea6d216f53a90af99274853d4da42dea75215f53690b7a6f7f4efcfc89f6000003111f3343a90afa9b485bd4ea42bea6d216f53690b7a9b485bc91a421e88d210f53a90afa9b485bc303ef5fbf7cf5fa000006445e89f5a81ff7baafd400000c447ccccd42229e66a75215f24e90a79234843c8ea42be455217f53690b78429e455217f57298a7abd4c43c51a421e29d214f14e90a7a5337cf79c4bee1000003111f3353a90af91d4857d4da42de455217f53a90af8421ea6d216f54690878629e1a931111fa2b34c47c30001cbee5d72f3800006443ea6d216f1529887f77fa7fcf69640c00003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,58),(2,38)] 0 65 77 0x2274853ce2af8447d14a427e673dffbff7fa000000000c447cc93a429e14c992264c88000000003022f0c7fb77feff40000000019137ef7feff9fe8000000003111f44690879274853c3e7efdfbf7cc000000006445e8a5213feeffdffb7d4000000006223e6179bf2fb7e6f000000003024f33f67fdffbfd6000000006223e8b5211f44690879a29484ffebfb7feff5c00000001888f9a234843d11a421e88d210ffcffdffbf57800000006223e50d014f24e90a7a274853ffbff7fcff5f00000001888f848006200330000000000c48fccc53a429fbcffbff7fafc0000000c447cccd51a421e66dd7fbfe7fafe0000000c447cc8ea42be49d214f17a98cca0f59941e80000003220f0857ffb7f7fef75fa0000001888faae484fd23ad8847d11a421e6632d4c427e49d214f490809fa9b485bc017f353a90afa9b485bc210f15a908fef47e8f4fe9be0000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,58),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,58),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed58 : checkOwnerSeed 39 58 = true :=
  Free.cover_seed r39 (by decide) top58

set_option maxHeartbeats 0 in
abbrev top59 : Free.Cover 39 (Cert.seedSt 39 59) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,59),(2,38)] 0 0 29 0x42de10b7842de4dd317f0c5bd522421e44e5c4629e1087842de291210f53c90af800000410000040000032003fbb34d46f47000006243ea91210f45489087aa44843d5ea621e8a65010f52c80879394c53d5b2027ea91210f5489087a9c485bd5ea621eaf5310f5489087800801000000010000032000715c6f8f819000006243e6a71216f53890b791e4053d5ea621ea5d010f1489087a9e4857c00040022042200000019000647f0be7b8b800003121f47a98879154053c210f154909f842be291210f000004080110200000064000f37efe85b8e00000c487c310f0c53c522421e62a1017f27298a793a404fd5f2021e6af5310f00000400000000000006400055763d1ffae00000c487d4ca021e2a1017f55c80b7ab6404fd5aa027e4d9014f0857d5ea621e2a9213f15298b78000000020000100000320001bff5b43dc1000006243eae5314f57298a7842fe10bfa1394c53c217f3562809fab94c53d5ca629e0000220400080000000c80000a317d3cb7400001890fab74c4fd5ba627e45d014f005fc000000a044208000001900001b6be679ef000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,59),(2,38)] 0 29 34 0x18ae4847cd4e242de26dcac60fff76ffbbdfdc00000c88fc307ff9ff5ddefbf00000604de491210f232909f916485fc3077e2e9ffcecdd00000604de1087a9c485bc8b242fe10afa2bd4c43d017ceedcf50373800001888fa244843ccc522421e2a1214f53c90afa9e4857c522421ea71216f52c90bf98a44843c8b242fea71216f53890b7a9c485bd4e242de90d315f085bd5ca629e10bf8034cc7936792e800003111f3352c90bf8a44843d4f242bea59217f53890b7941404fd4e242dea71216f0c05fafffbf3e7fc000018137a2042fe01f70dadd9f6ba00000c447d4e242de64e1011f27298a7a434c57d21a62be90d315f57a9887842be801ff7f6f794b8e00000c447cd522421e1aa33111f86a8cc447e1b24b01379434c57ca12021ea65013f5489087916485fd21a62be10afa9c485bc552427e18bf802b9efb4e4e67000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,59),(2,38)] 0 34 39 0x68b9211f33353890b7a9e4857d4b242fea71216f52c90bfa9c485bd4e242de691210f2489087a14843108f916485fc8b242fe459217f53c90afa9c485bc216f37088a7a22a7a13a23c7b2e000003111f3454909fa1e4857cc210f53890b78427ff54fffa9ffe00000c093d4e242dea59217f0e09f808fd4e242de10878421e879215f085bc3000fbdfdbd7fdb00000624de10bf8ef61ceaf63bae800003111f33554909f9a96485fd4e242de2ad017f54890879154853cc8b242fe459217f0857c3000ebffbfdbd5f00000644de82bb77f2f694bb600000c447d152427e291210f4489087a9c485bd552427ea71216f0c3fd4fbfff739e000001913786a8cc447ea79215f53890b78a44843d4e242de1aa33111faa44843d4e242dea71216f2489087841fff7defabbffe00000c09fc27c72023f227e66014f23c90af8a44843d22a61cf76ffdf9afde00000c09bd4f242be459217f54890878a44843d10316f56e989f8622022316292e000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,59),(2,38)] 0 39 44 0x33345090a79a9c485bd4f242be671216f49680bf85eff53dfe33bfd600000c093c8aa429e691210f53890b7842be6e5314f437c88a7aa44843d1c67efcdcd2f64800001888f9a4c484fccd262427e931213f08a844422a11508000001890f85cfb555ef9b6fa800000c49bcce242de679215f33890b788c23b00bf9244843cce242de659217f3389bef7ccbfec6f99000003226f3489087a21bd4453fa1ca5f8d33ed6c00001888f99a244843cccce242dea79215f32c90bf99c485bcce242dea71216f08d974db2eb365d40000181279a44843d522421e8895ad70defd9fda200000c447ccccce242dea91210f53890b79954853d0e3998043c8b242fea91210f32a88a7a1b94c53ef6fedc4fd3ff6800001888f9999e4857d4e242de671216f0b7dbaeddf66fb7400001810f86773a2ee751dcea00000c093c210f37488a7a5effcebbfc3feb800003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,59),(2,38)] 0 44 48 0x33333333c90af99a44843cd22421ea59217f348908799c485bcce242de691210f34890879a44843c2cade16f0b595bc000006243ea55214f333890b799c485bcdca629e291210f085ff3130a307d3cb7400001888f99999a84853cce242dea59217f3489087a1e4857c1dddeaef575bbbd000006043e459217f22c90bfab245e9f8ff77d3f3fc00001813799c485bcd22421eaf5310ff8f636d5ccf3df000006223e666671216f33890b7a96485fcd9a02de671216f33890b799e4857ccf242be1087842be8291210fbdbf93f0f87dd7000006223e6666671216f33890b799c485bcce242de671216f0bd7fefafdf75ffc000018127888ffffdf7baaffff800003017f33890b799c485bcd22421e459217f22c90bf9a44843cd72423e6e5314f57a9887bcf51d5a8477ed800003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,59),(2,38)] 0 48 53 0xd122421e13df1df8ffc7800000003121f309ff8efc7fe3ff0000001890f9a44843d4e242dea59217f53890b7a9c485bd4f242bea71216f53880b7916485fd4e242de291210f52c90bfa9c485bd4e242deaf5310f57a9887aa44843d3479c551be3e16400001888f9a04453cccd42429e66a71216f53890b7a96405fc922421e15dbb56cddab76e800003022f22c90bf916485fc8b242fe459217f41489087a29e4857ff1b23e85f3dc5c00001888f99a44843cd4e242dea71216f15680bf99e4857c21fe8bf47f83fd1000006243e1087a9c485bc8b242fe10afa0a44843ef6fe6f5fd0b75c00001888f9985a7bf57dfebe00000000c48fcd4e242de691210f33890b7a1e4857cd22421e09dce8bb1d4773a800003024f457a988799e4453dc7eebb9fe3fe6c00001888f99a84853cc35dffaff7d5f800000006447e6671216f22c90bf91e4857c8b242fe671216f33890b7842bea75114f53a88a7a252efdffada1ee2800003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,59),(2,38)] 0 53 57 0xcd42429e6666a59217f53c90afa96485fd4e242de17b5fdb6bfeed7f800003024f22c90bfa9c485bce222bebd6fe5797bfe00000c09bd10217fb0fb86d6ecff5d000006223e666a71216f35489087a9c485bc8b242fea71216f53890b7abd4c43d4e242de9e3ff776f794f8e00000c447cd22421e66671216f0840800204001020000018117a9e4857d522421e459217f09d7eeb2fdf75fbc000018127916485fd522421e10af8a44843d1ea621e180069cf4eea76d000003221f13e9887e6eedebb1e7e8f000003111f335090a79a9c485bc2cb7fb86ffd2dff000006049ea59217f53890b7916485fc2fbe3be7c7def8f000006049ea71216f23c90af86a8cc447e1087a9c485bd5ea621ea79215f15298b7de7fdd1a6a37e3800003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,59),(2,38)] 0 57 63 0xd172423e66a79215f53890b7a9c485bd4e242de491210f25090a7aa44843d4f242be2a1214f1489087ea7e57e2fe7b6c000003111f45090a79a84853c942429e4a1214f53890b79284853d4f242bea71216f085bd5ba627ffbdd77ebd9eeb800000c447ccc229c10f0a785380000006243e6a59217f53890b79244843c942429e10a79a9c485bc8b242fe459217f0857c4444003cbfefd7fd780000198a7a7aed9fcbda52ed000003111f3354890879a9c485bc3cb7f996ffd2dff000006049e19fffcffbe6fff3800003223f2489087916485fc8b242fe71537cfe9b7bf8fd7600000644de1087a9c485bc8b242fe459217f0857d5ca629e8a71216fbdf39b73d40dce000006223e6891210f3353c90af8a84853d4f242bea79215f5489087a9c485bd4b242fe6a91210f22c90bf916485fd4e242dea71216f22c90bfa9c485bd21a62be10b78629e18a7f634c47936792e800003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,59),(2,38)] 0 63 77 0x8a3affddffee0000000003213f325090a7beffdff9fe0000000003111f325090a79deffdffbfe0000000003111f344890878021e62a1214fddffbbb7fc8000000006223e892174423e67dbff7feff9800000000c447cc013f30847cfd7feefd7f3800000001888f99a244843fe7feffdff3c00000001888f998421ffbff7feff8f00000000c447d122421e66891210ffcffbff7fcec00000006223e8a1214f25090a79434053c942429e10a7a244843ff5fefdddd3f80000001888f9a84853cd0f242be23091c7ff377ffffa6e0000000c09bc2dd3e2ebf355f00000006047e879215f48e80879244843cfe4eadfcff3fc0000001888f9a244843d4e242dea71216f25090a79284853c942429e2a1214f154909fdeedcb7bfe7f40000003111f354890879404047c8fa027e10a7aa44843ff7befcdfd3ff0000001888f99284853c922421e4a1214f43892ab35dbd546eb0000003026f3fdf7bff76cffc0000006223e6a1214f3353890b79284853c57a02feb0d414f489087842bea79215f53890b788ba5318005cfffe6ffe0000003223f1489087eecddefbfe7e80000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,59),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,59),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed59 : checkOwnerSeed 39 59 = true :=
  Free.cover_seed r39 (by decide) top59

set_option maxHeartbeats 0 in
abbrev top60 : Free.Cover 39 (Cert.seedSt 39 60) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,60),(2,38)] 0 0 30 0x10b78a94853c216f58698afa434c57c216f58698afac34c57d61a62be4e5314f085bc216f4007a4f2d5dcebe000006223e475216f0c5bc8b2029eaf5310f56e989f917485fd5ba627e295210f001000004108200000064005efddf58663400000c487d502027e45d217f627e2001f5fcffd7a9e000006243e6295210f14a90878a54843c55a02fe281013f27298a78ab484fc00088100200400000019000425c7eaff4f000003121f57a988791e4053c52a421e4e9014f0d59a888fc52a421e275216f56e989fab94c53c000001002004000000190003bf56f8f346000003121f14a9087ab74c4fc300037d6ffdadf6000006049e46d014f51300036fffedffb4000006629e0002808000000000000c80008b6b7f7fed800001890fabd4c43c300013fedfd6ffa000006043e461014f085fc217f0c0004f3f7d67ee8000018127ab94c53c000000801002800000190000bf67d4df8c000003121f427298a7ab74c4fd00000022040228000001900003fb3f6ab8e000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,60),(2,38)] 0 30 35 0x45e908f9999d485bccba42fea75216f33a90b7a9f4857c8ba42fe2bd211f53e90afa9d485bc3000d7e6bf15f9a000006443e15f4b25ffa9f7c00000c447c55a427e2a5214f333e90af943404fc92a421e45d217f234809f917485fc52a421e45d217f22e90bf842bea7d215f14a9087ab74c4fc3001f5ceffcafb800000604deadd313f15290a781dbbde794c40e000003111f53a90b799d485bca12027e45d217f22e90bf917485fd21a62beae5314f4403ff776fcdb5b8000006223e6675216f15290a799d485bc54a429ea5d217f0857c215f14a90878a54843c92a421e2ad017f24a9087842be45d217f085bc5ea621e01a05bdaabd57c00000c447ccd61a62be50d315f54a90879444053d4ca021e501013f27298a788b15b00bfac34c57c9ca629e1ab35111f917485fd5ba627eaf5310f33a90b7806d1bf19e0ed3000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,60),(2,38)] 0 35 40 0x344a908799999d485bccba42fe65d217f15e80b799d485bccea42de47d215f53e90af861ffefff7f33ffc00000c887c57a423e45d217f37488a7ed3d9cf76c07df000003111f0843c210f0843c57a02fe10878421e45d217f0843ccba42fe675216f3456e989fbddfbfb5fe09cb000003111f33343e90af9a9d485bcccea42de675216f54a9087997485fd52a421e675216f0e120808fc8ba42fe22e4d467ffedff5bafdbc00000c89bd4ea42de870303b5bbaef7c00000c447ccd12a421e8ad213f33156909f998a54843d4fa42bea95210f33a90b78ad405bc92a421e45d217f23e90af91f4857c8fa42be18d7ebbafde55fb000003024f0c5ffdf7feb6ffe80000181378a54843d4fa42be45d217f14a90878a94c07717dd7b6e6f800001893786acd4447eaf5310f414898b79b64453cdb2229e1ab35111f80a2b930140d01000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,60),(2,38)] 0 40 46 0x66295210f32e90bf99d485bccea42de1443d01278b2405fc8ba42fe67d215f37a9887abd4c43fe6fdba9bf75ed800001888f999999d485bc52a421e675216f35e80b7917485fc8ba42fe6e5314f37298a7fd3e87f72effd7000003111f330be6f97e9ef7000000001813fa9d485bccea42de495210f334909fa9f4857cd2a421e6e5314f53a88b79b74c4fcd4a429fa77efedd7bf83800000c447cccccea42de45d217f55e80bf91a484fccea42de675216f14a908799d485bd4fa42bff6eefb9f1b737c00000c447cd12a421e6666675216f0853ccba42fe695210f33a90b785cfbe7b0f9b7efc00000c49bccfa42be6659214f33a90b79164853cd2a421e810bfa5c5426b566f7dc000003111f344a90879999d485bccea42de675216f33a90b79254843cccea42de6ed114f453a90b7f1ef2bc7fa7ed7000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,60),(2,38)] 0 46 51 0x66a5214f333e88a799d485bcd2a421e13f6d9b6fda7edb000003121f0a29f8493ccea42de6695210f22c90a799f4453ccfa229e10bfab94c53f62ecbb3bb7f6e000001888f999999a94853cd2a421e695210f34a908799d485bcd2a421e1800e97f6beb5dd000003121f7b4e2dadfdffbe000006223e666695210f33e90af83beeef7cdfafbbc00000c093ccfa42be459214f22e90bf917485fd0cea229e8973fefd8f537e3800000c447cccd2a421e695210f333a90b79a54843ccea42de108f99d485bd5ea621e8af5310f4f9bf7f63ed571c000006223e66695210f333a90b79a54843ccea42de15fffa6fcbeffcd000003026f33a90b78aab35109f9a54843c8ba42fe675216f22e90bf86acd4447e2bd211f34a908799d485bce0a229e295210f56e989ffd650cd67a66dc000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,60),(2,38)] 0 51 56 0xcd12a421e66666a75216f53a90b799d485bcd7a02de495210f22e90bf917485fc8ba42fea7d215f0c3fddcfeee6f77000001911f86bd14443e8189fa2bd4c43d4ba42fed4e217c679760c00000c447ccd4a429e67d215f52e90bf99d485bd4ba42fea7d215f53a90b785fefe7bdfebfbfc00000c093c8ba42fea7d215f44a90878af4847c8ba42fe977f49a5abb9f7c00000c447cd4a429e66675216f23a90b7917485fc8b2429e45d217f22e90bf99d485bd4fa42be675216f414a9087a2bd4c43fecbdfbbeb0cc6800001888f9999a54843c8ea42de2bd017f22e90bf917485fd61a62be1800fbf3efcfbd7000003222f4eb7f5f4ffd7a9e000006223e6895210f3335290a799a54843cd2a421e1ab35111f9a54843cd2a421e495210f34a9087917485fc8ea42de70d315f14a9087e96c25c7eaff5f000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,60),(2,38)] 0 56 61 0x1a84453ccccea42dea5d217f53a90b7a9d485bd4fa42be45d217f23e90afa9f4857c57a423ea75216f0c0034f9afc57e6800001910ffd7d0c97fea7df000003111f335290a79a94853cd0fa42be47d215f24a9087917485fc8ba42fe45d217f34a9087917485fc8ba42fe10afac34c57c52a421ea75216f4156909fa6ddbade794cc0e000003111f3353a90b799d485bc57a02fe45d217f22e90bf917485fd21a62be18a7a279ffb3b7e6dedc000003111f33353a90b79a94853d4ea42de895210f52e90bf99f4857ccfa42bea5d217f14a9087917485fc264c913264c9932000006045e695210f22e90bf917485fc216f37a9887ed6812f6aaf75f000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,60),(2,38)] 0 61 73 0x68ad213f3456909ff9dfbff7f6f000000003111f44a90878577febbf6fbe00000000c09bc94a429e68ad213ffbdf5deffcf000000006223e64a5214f28880a7fcfdbff7fefc00000003111f3256909fa484043febfd7fbff7f00000001888f85b2f69ff763e00000000c09bc8fa42be87d215f17298a7fdbfbff77efe00000003111f323a90b78427e475216f156909f8ab484fc54a429ff77effdf5b720000000c447d12a421e66a75216f53a90b7a9d485bc8ea56eae780ed95c0000000c49bd15a427e6495210f25290a78a54843fe36575af77be0000001888f99a254843d14a429e895210f24a9087a61f3bff7feffc0000003111f44a908799294853c8ea42de475216f45290a7a1f4857d14a429eadd313ffb777feedc3fa0000006223e666176ed9bb76eddb8000003022f43e90af91a484fc8ea42dea75216f13e90afa9d485bd52a421f73f6ffdb736f2000000c447d15a427e695210f25290a7a9d485bd4ea42de69f77affdffaf73000000c447ccccd0fa42be6675216f353a90b79294853d4ba42fea95210f22e90bf99889afb7e3ff7fedbf6000003017f25290a7888afa673d33ce99ee00000320330019800cc00000006047ea95210f15290a7a5c0c0ed6eebbde000003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,60),(2,38)] 0 73 77 0xc94a429e6f7febfdff8000000000c447cc94a429e511014fbbfe7feffd0000000006223e64ad213f3dbff7deffd8000000006223e68a5214f25290a7f5ffbf77fee000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,60),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,60),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed60 : checkOwnerSeed 39 60 = true :=
  Free.cover_seed r39 (by decide) top60

set_option maxHeartbeats 0 in
abbrev top61 : Free.Cover 39 (Cert.seedSt 39 61) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,61),(2,38)] 0 0 30 0x108798421e1803f7efdfaf76e000003222f23e80a78421e46d013f0843ca1a62be4e9014f0843c8c242fe1087842beae5314f34090af8621e009ddb9ea06c7000000c447c210f0843c310f542809f8621e10878421e0000020040000800000c800fb713f67fda000001890f98421e2b1310f0843c310f0843c90a027e48d211f0843c210f30843c310f0843c210f0004108000000800000640021462fa3966800000c487d5ba627eadd313f0c43c210f27298a78621e10878621eadd313f00000202000a000000064000debb1f3e8b000000c487d4f242deae5314f0c43c310f0c43c9ca629e18878002084020010400000320000e757b9dd64000006243e1887842fe47d014f127298a78421e10bf8621e10bf86ed9404dea79216f0843c217f0000000200000000000640005f9b9b1ec8000000c487c310f542809f862deacd016f0843c310f30843c00004000010000000019000037efec5bac000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,61),(2,38)] 0 30 36 0x210f33160908f9a04857c582423e679216f160908f9304847c21ffe53ffe83ffc000006049e1087ab74c4fd5ca629e818878ad70deffcdda2000003111f111107eeffafddc000000006621e610879234047c210f34090af8421e1087918485fc210f0c43d0310f56e989f83bf7feb686b8a000003111f0843cc210f33c90b7918485fc210f0843c310f40c43c1ffbfb7be23c7000001888f9842be1087842bea79216f0843c210f0843c210f0843c91a423e10af918485fc210f0843c215f33c90b7842de887930002fe7bfdf5f400000644de10af81e84e88f4e8b8000003111f3353c90b7a98485fc210f44090af86b0dc447e1087a9e485bc201fed7ffe9fbf4000006047e1087aa04857d0310f0843c02baaf5ee1ed9000001888f8421e6610b7842de10878421e4e5314f246908f842de1087ac34c57c216f16a9800f05335e0a26000003220f54090af80591fc2fcee2e000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,61),(2,38)] 0 36 40 0x210f33333c90b79857e7d6fcfe1f9f800000c093ccf242de4514fc029e1087918485fc3effebfbfd1fd7c00000644de10afaa04857ccf242de1801f7effbc7f9e000003223f0c43c210f4666ef6cef1f428000006223e108786dffd7f7fb9800000000c89bcd162427e108799e485bc210f0843d4f242de681215f23c90b78421e10878421e10878421e108799e485bccc242fe1b047110f8421e1887a3ce2b8df470b2000003111f330843ccc210f30843ccc210f0843d4f242de1087867fbdfbdefaef7800000c88fc337fefeffdd5ff8000006049e19cf973e7ce9f3e000003022f23090bf8421e108791b484fc210f12586e213f0cdef997ff95f320000019137893a7318a78676b9dfefe873b800000c09bc317fe9dbf693ffc00000604fe1ac37111fac34c57d030018bef3dd733c00000624de88188782105463081b04000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,61),(2,38)] 0 40 45 0x421e6108799b484fc210f336909f918485fc2f7defefb7ddf7c000006049e108799b484fc210f436e989fa79ff7669acdf8e000003111f33458909f9998485fc210f0843c210f22e90a78421e6679216f23090bf8421e10878621e1087ebb77f2f484bb6000003111f30853ccc210f0843c3f7eeedffcdfdc000000644de120400102040810000003022f0843d50242be65d214f09efeb7f7b73dfd000001810f8421e1087918485fd22a6ccfd7bfd91fef000000c49bc210f32e88a798421f4394bf1b33dad800000c447cc210f0843c210f33c90b78421e679216f23090bf8421ea81215f0b0608183020c1800000181178421e679216f33c90b79a0621fef7dc58ed0dec800000c447d152429e6666661217f0843d50242be661217f33c90b784f0a5853c29e14800000c487c8c242fe679216f0fafeaf8af47d5f0000019137842de810bfe1f70dadd8feba000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,61),(2,38)] 0 45 50 0xcd162427e6679114f0843ccf242de108782ffdddfdbfbff7800000c093c210f22e90a78421e679216f0843ccf2229e1801f7fb7e4ffbe000003126f33c88a78421e18bfe33f7e666c7b24000003111f0843cc210f0843c2fedeffd3fdfb7c000006049e1087a1ca47108f8421e1087842be61087fb7f37ebec5bae000003111f30843ccc210f35490a78421e681215f0843c210f33090bf98421e108799e485bccf242de108799e485bc210f085bce12229e10bfd8d331e4dce4ba000003111f30843ccf242de679216f08d802c03601b00000001890f9a04857d2323f9ecfaf3f3ddf000000c09bc2003efffcf87f7c00000624de1087fbff3aeef4ffae000003111f333334090af99e485bccc242fe10879a04857c27ebaf5deacfd74000006043e1087918485fd2622fb7dfe9df2fff800000c09bccf242de1087a71ec6daf1ce7be000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,61),(2,38)] 0 50 55 0x30843cc210f53c80b78421e46d213f0843c5561b884fc5a23eaedfacfd1dff800000c09bc210f23090bf8421e10afab94c53c50242be1887fbe776e7a81b9c000003111f330843c210f0843c1fedefedbfdfb7c000006049e10879174853c210f34090af8421eadd313ff6fedc4fd9ff68000006223e666666108798421e1087a98485fc210f0843ccf242de10878421e1affb7fbb5ef6fe000003226f0843c210f30843ccf242de10878421e86261462fa396e800000c447cc210f0843c210f0843d4f242de108799e485bc59202de10878421e1087875ffdfb3eb3fff000000c49bc210f340c43c210f735efc9958ff18000006223e66a9214f34090af98421e679216f0bfffab67ff7fd6000001893799e485bcd0242be679216f0843c210f34090af842de1887a3bd873abdceeba000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,61),(2,38)] 0 55 60 0x843ccd42229e61087918485fc210f54090af8421e1087918485fc210f0c43d0310f56e989fcbbf5feb687b8a000003111f3330843cc210f33c90b7918485fc210f0843d14f242de98ffdbdbdf13e3800000c447cc210f33353c90b78421ea61217f53c90b78421e10878421e10878421e15f9f73f3fe7e7e000003024f0843c8c242fe10878421e481215f53c90b7842de887930002ee7bfdfdf400000644dea79216f53d08d11e9d970000006223e66661087998421ea61217f07fff99f7ff7f3700000181378421e10878421ea81215f48a8fe3769effc6fda000003026f34090afa617559e39cbfbe000003111f09dbf3efdfb70000000018917998421e66679216f53c90b78421e108785ebd5a75eb97af000000c08bc8c242fe479216f0843c8c242fe10878421e1800535e9ca6b92000003120f54090aff8d91dc2fcee2e000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,61),(2,38)] 0 60 69 0x3330843c210f353c90b7842bfaefdffbde1ec0000000c447d162427e610878421e173471b3cd8e680000003021f458909f8421e881215f242809f8421e10878421e10b7f2c52fe7fcf680000003111f30843c210f323c90b79474043cc210ff7dafec7f9ff00000006223e8a9214f3330843d4f242de49d011f0bbd9bff7f73bf0000001813791e485bc3efeebe3bd9fd4000000644de987dd3ebf73fe8000000c447c210f3333c90b792a4853c28a7e024f0fbfdafeff57f5800000191378421e10afaa04857d4f242de1801b7fffbcfeb0000003226f0c43dd9dbdf7fc7d08000001888f99a204857c210f25490a7a204857d552429fedf5ff9fd3fee000000c447cc210f0a96b2b5b5a5000000001890f9a2c484fc210f0843c210f53c90b7a204857c8f242de10878421e10878421e10878421e2a9214f53090bfa88801e77effefdbc000003314f0843c310f479c571be9e160000006223e6108799a9e485bc8c242fe479216f53c90b791e485bc21dfe03bfe077fc000006049e1087ab74c4fd5ca629e81887dad70deffcfda2000003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,61),(2,38)] 0 69 77 0x210f158909fa2c484fcc374c2226f335feffddf80000000006223e8b1213f25490a799dbff77effc8000000003111f460908f8421e8c1211f3d7feffddf98000000006223e108792a4853cf9ffbff7fe7000000001888fa2c484fc210f30843cfdfbbbf3fe7800000001888fa2a4853c952429e67e7fd7fbff3e00000000c447cd10242be108792c484fc2e9cc74e6b87000000006047e1087fafd7deffcf400000003111f0843cc952429e64a9214f458909ff97f7eedfcfe00000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,61),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,61),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed61 : checkOwnerSeed 39 61 = true :=
  Free.cover_seed r39 (by decide) top61

set_option maxHeartbeats 0 in
abbrev top62 : Free.Cover 39 (Cert.seedSt 39 62) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 0 30 0x2c130001eb3281d600000006441e2ad214f58698af8a74843c314f48698af8021e481014f14e90879394c53d50a42be4f1014f005fca1a62beb0d315f085bc53a421eaf5310f56e989f801c5599e0f870000003111f356e989fabd4c43c57202de4dd313f57a98878000b0300480880000032001c178f54fe68000006243ea7d216f57a9887ab74c4fd5ea621e47d014f540809fa994043c017f16280bfab6404fd5ea621ea7d216f57298a7abd4c43c0020a51020844000001900006340ba4b40000003121f53e90b78a74843d5ba627ea2f58c621ea71010f542809f802fea7d016f23090a7ab9404fd5e2021eadd313f56e989f8a14857c0020240480000000001900028a470a3f2c000003121f085fc314f0047c010f23880a7842fe4fd014f085fc9da029e10bf9394c53d5ea621eadd313f085fc217f0000080100240000000640003cf60c930c000000c487d5ea621e4e5314f23680a7893c4053c9ca629eaf5310f57a9887ab74c4fc000021142094400000190000f3d8324c30000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 30 34 0x19a2b4853cd0fa42de67d216f0857c215f0857c8ca42fe183fcff5ffef1fc000003026f0857c8fa42de183fe5bffca77f8000003024f0c0507acca051980000019107842beae5314f37a9887a99485fc215f005c55afd56c88000006223e62b5213f3323290bfa214857c3888a023f005fc8c2429e465217f0c0bf4fd7f978fe00000181278421e465217f0857d61a62be1802e5f72fa935c000003221f57a9887a20066fe9ed0b218000003111f3085bc216f085bd4ca42fe10b78603fbfbfde3f7f000000c89bc53a421e481014f085bc017f238809f842de10b78603eb7fdeebd6f000000c09bc50a42be2c5211f085bc35a72223f54290af80a8ea472a1d6c000003111f315690a78a14857c35a72223f54290af919485fc53a421e29d210f14e9087923404fd4e2021ea65010f48698af91c404fc57a02fe4e5013f53290bf8a74843d61a62be29d210f414290af8054941972f850000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 34 37 0x33314e9087999a9f485bc211204489102448000006045e11ffcefdff6bfec000003027f23290bf802fe47d216f0ceff73fcfd5fe600000181378b14847c8ca42fe10b7ab94c53c3001934c9a44c30000006243eaf5310f57a98879b74453c3515f63dd0e14000001888f999998a74843d4fa42dea85215f28a809fa9c4043c9ea023e137310137a9c404fc21ffdf2ff79bff800000604fe18fde5bfbea5f7c000003024f14e90878b94c07930af2604e40000019127aa74843c5ca629eadd313f02eceb327598b8000006223e82c52460fb97dcbea000000000c887c56a427e87d216f15a909fa214857c55a429e82c524423e67d216f155a72213f14e9087aa14857c8e2021e67d216f23290bf91c404fc53a421e285215f23290bf8a74843c53a421eae5314f56e989fa0154b159724b70000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 37 40 0x3333330843d4fa42de485215f23e90b791464100a7999485fc3acfd67eb3959f8000006443e108784dbb2ddb6e1b76000000c087ccfa5f77afeffe2f5f000000c09bc210f0c0772fb97c4aee000001910f8421e6e9114f0843d8bb3acc9c762e000001888f86ddfbf7efd9800000000c88bd15a429e629d210f45690a79454dfa67defff0cc000000191378a74843d15a429e29d210f1609bffe7e7bfe7dfc000003226f09f9e6ff3dd3e7a0000018127844042040080840000000c55d73b7feb2f7600000181b799849f7f1ebffe3f3c0000018137848800402201100000000c487c53a421e222fffb5f7bf9fff000000c05fd163998043c2807a023f14e9087919485fc90a42be485215f09df76cfffb2fd800000181378ad4d2fe7fdba53dfe00000181378421e465217f0852c29654b2a58000001890f8a74843c215f14e90878a74843ce1a62be86e1114f37088a7b4105518400218000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 40 43 0xd13a421e62ad214f33e90b799f485bccfa42de485215f33e90b79274843c93a421e485215f0d69c888fc2daf5f7cf95efe800000604de465217f37a88a78ad484fcdea621e99b7bb31703fc6000000c447ccc56a427e666ad214f333e90b799f485bccca42fe685215f33e90b7999485fc5a202fe67d216f33e90b784b7fbebfd4bffd000000c09bc33efdfbf7ed5fb8000006445e10af9a14857cde2229e6f1114f4085fe217156bf15b22000001888f8c04b27c3fdfec700000000189378466fb7fd4c9c00000000c49bd16a427ea7d216f45a909f9a14857cd0a42be142840a142850a0000003122f33e90b789ab3110a7999485fc90a42be451114027e450cec029e465217f14e90879214857c8ca42fe29d210f53e90b79a74843c30001d66505acc8000006241e6ed114f37688a7f154b159724b70000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 43 46 0x109f9984fb51f6f9f3aa0000000c49bcce2427e685215f338909f85870a1c3870e1c000000c08bccfa42de465217f0a0198087ccfa42de671213f338909f99c484fc2f3ddffd6e5bff800000604de671213f33e90b7842de69d210f0801f37fdbf6dbe000001890f99a4453d1aee2accb07c38000001888f9a2d484fd15a429e67d216f344290afaa14857c4d69c884fd50a42be665217f24290af99f485bcd3a421e49d210f38a80b785dfbbff6ebb7ff000000c09bc2bfbdf8fb3dfdf800000604fe471213f33e90b79c74bebf7fe75d7ffe0000018137999485fcd3a421e29d210f3869801efcffbef97c000003120f437e88a7a3354941932f850000003111f333333e90b799f485bc214f33290bf99f485bd5525fffbf3df2bfff000000c09fccc2429e157fefddf8efff8000003026f33090a799f485bd10a42be465217f23290bf83f7fb7fff6bf6f000000c09bcd0a42be2c5211f33090a7842de6e5314f33088a7c7a8ea470a1d6c000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 46 49 0xcd5a429e689d210f33e90b7999f485bd4ca42fe69d210f33e90b7831ffbe3eff87ff000000c093cd3a421e14b962e58b872e4000003022f24290af9bb405fc8e2427e465217f23090a7919485fc1fbddfdf7f5bff800000604de67d216f362908fa434c57d131754521851f96000001888f9a314847c5e25ceca7673b3800000000c487ccccccfa42de140800204081020000003022f33290bf9a14857cd0a42be67d216f33290bf9a14857ccfa42de17ef6ffdcfefbdc000003024f33e90b785f3e3cf973a7cf000000c08bcd0a42be14a942a54a852a4000003122f2768fd7e9fadf2f5fc000003024f23290bf919485fc35a72223f0c01b7fbef77f3c0000018907a2042fe44c01e12eb349000000c447ccc289102448910000000006045e689d210f333290bf99f485bd4fa42de685215f33290bf85feebf77bbbfdd000000c087cd0a42be92d017f33e90b7919485fc36efdf2ddf5e5b8000006241e885215f58698afa42ee0bc6aa7f74000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 49 52 0x689d210f334088a79a74843cccfa42de69d210f34e908799f485bc2fffd71b7fdfee000000624de69d210f34290afa4b405fc8e2427e485215f23090a7919485fc3affdff9b55fff800000624de67d216f362908f9a04453cd02229e681114fc5d5148e147e58000006223e66ad214f334290af999ab4853cd5a429e1453f09278514fc249e0bd3d013791413f009f99f485bc8ca42fe465217f09fce7e77d33f9c000001890f919485fc27f39f9dfc4fe70000006243e67d216f34290af919485fc53a421e67d114f34290afa9f4453c217f57a9887b154f3c8324c30000003111f335690a799a14857ccccfa42de6ad214f0a21e8493c2887a124f35a80bf83ef7bfdcffbbdf000000c093cd3a421e465217f23290bf8510f4249e465217f07fee4ff9d97fba000001812799f485bcd0a42be691211f348908f8a74843ccf2229eadd313f457a9887b154f3d0324c30000003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 52 55 0x45a909f99857b31fbfef26a0000000c09bcd5a429ea85215f34290af86fdfbd3efdbbf7000000c88bcd0a42be465217f15a80bf91f485bc8fa42dea85215f34290af85b39998ece3673000000c087c8ca42fea7d216f085bc53a421ea6f4fc621eaf5310f56e989fb5dc5499e0f870000003111f3339088a799a74843ccd3a421e685215f53e90b79a14857cd0a42be0fbdade5ef6f7b4000003021f24e90879a14857c8fa42de465217f0befb7faffd77fe00000181379a14857ce1a62be90bb82d1ea9fdd000000c447cccd5a429e6666140800204081000000003022f44290af99f485bcd3a421e485215f09ff877c7fe3ff0000001890faa14857c8ca42fe0c445011f9a74843cd3a421e69d210f34e9087919485fc27fe1ff1ff0ffc0000006243ea85215f33e90b78407fbfe7c7beff000000c49bcd3a421e90d315f57298a7a058c0b19a0d964000003111f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 55 58 0xcd6a427e66931114f333e90b786b4e4447e1c445011f9274843c8ca42fe485215f14290afa464b77e7af6ee7df40000018937919485fc215f34290af8af4801e7af6ee7db40000018937a646ee5d6d8b35c000003111f333333e90b79a74843ccfa42dea65217f0a9bf5d36d37fbe0000018137919485fc2989e027f23e90b79cb405fc90a42be47d216f23290bf8777eb6fdeebdef000000c09bd50a42be2c5211f14e9087842de1ad39111faa14857e3d47523950eb6000001888f99ad484fcd5a429e67d216f335690a79a14857c2dffd1bffe17ff8000006049e685215f23290bf99f485bc93a421e69d210f060198087cd7a02de157ae5cbd7af5e8000003022f238909f91f485bc3ffbdd9f1f57fb000000624dea65217f14e9087aa74843ce1a62be29d210f414290afb354941972f850000003111f = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 58 61 0x33333334e908799f485bd50a42be47d216f228066011f23290bf85fdfa7ff7fbeff000000c09fc8ca42fe14992264c983264000003022f0bcf75cdf796fb800000189378a74843ccea603dafefa7bb5f000000c89bd53a421e6e5314f56e989fb17635993aec5c000003111f35088a785effb2ffffa400000000c483cd5a429e67d216f34e90879a14857ccfa42de14a940a54a852a4000003022f33e90b7851a3068d1a3468000000c08bd4ca42fea85215f24290af89f485bc8ca42fe69d210f34e90878a14857c8ca42fe29d210f53e90b78a74843d5ca629eadd313f4e2a922b2e496e0000006223e6669d114f3335690a7999f485bd4fa42dea65217f53e90b7919485fc2ddfcdbbfdd77f8000006049e47d216f23e90b783f7fbbdf7ebfff000000c09bc33feddffd7d5bf800000644de10afaa14857d45ca78c53d15ea621e10bfc42e2ad7eab644000003111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 61 65 0x3325690a7a9f485bc90a42be4ad214f0047c35a72223f09b745bb6dd36e8000001810f87ffeb7fd7ebf6c000000c89bc55a429e180ea5f72fa95d0000003221f14e9087a9f485bfafd3acedd7638000001888f999999f485bcccc8fa42de15cb872e5ca9728000003022f0bfb66fefff7dbc000001813f919485fd1da02fe465217f0bede3ffffd3f7c0000018137919485fce4a41f63dfdfd8fb2000000c09fc8ca42fe10b7aa14857c44400a0202060010000001980287bbbf2bf58000003027f15a909f8ab4853e3505f63dd0e14000001888f999999f485bcccd4fa42de148902244881224000003022f0bffe37effb7ff6000001813f919485fd25a02fe47d216f0beff33fcfd7fe60000018137919485fc32fb8d3ffdd73a000000644de465217f085bd5ca629e1801e3973e62e7c000003024f0c43c310f56e989fc6a23ec7ba1c28000003111f = true := by decide +kernel
  have h13 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 65 70 0x22d484fd15a429e8b5213f44290af92b4853d10a42be47d216f4988087923404fc016f45a909f91f485bc213f23e90b78a14857f9ba4e8cb97f00000001888f999a9f485bd4fa42de1aa51013f855efbf77ebbfc0000000c09bc95a429e47d216f44290af87f6fb7fffebf40000000c09bd4fa42de2c5211f14e9087c7aafec77a1f00000003111f15a909f86fd7bf7efdbb80000000c88bc95a429e521013f24290af91f485bc8fa42dea85215f53e90b7842be2b5213f17298a7f75ef5d7d8f300000003111f315a909f99ab4853c95a429e4ad214f242808792b4853c902027e47d216f096f77d7fad7fe000000181378a74843c215f44290af8b94c53eb3735ebf55b20000001888f8b24f9f97ff7fb700000000191378b64bdf23a7f7b60000000018137a2d484fccfa42de8b5213f25690a785ff98bffbfb790000000c09bd4fa42de4ad214f24290af9404047c8fa027e47d216f23e90b7a214857c55a429e2ad214f15690a790bb5d18bff154b35b72cb60000003111f = true := by decide +kernel
  have h14 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,62),(2,38)] 0 70 77 0x113a421e89d210f45a909f92b4853c56a427edbfbfb7fe8000000000c447d18a423e4b5213f005fcd18a423e2b5213faffde7bf750000000006223e2ad214f250809fa3d405fcd16a427e8b5213fcffde7bf758000000006223e89d210f15a909f92b4853d16a427fdbfbfb7feb800000000c447d16a427e6142840a14285000000003022f25690a792d484fc55a429e1797e9faff2f000000003024fc7dddfbfd5e000000006223e12044422a104000000003121f44e908792d4047c2fb75fbbfddf000000006043e4ad214f344290aff4feefcffa7800000003111f45a909f9a274843d16a427e15ab66eddba7400000003022f25690a7a4a4043d10a42be89d210f25690a7b6dc5fdfe2fc00000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,62),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.app (Cheap.HC.of h9) (Cheap.HC.of h10))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h11) (Cheap.HC.of h12)) (Cheap.HC.app (Cheap.HC.of h13) (Cheap.HC.of h14))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,62),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed62 : checkOwnerSeed 39 62 = true :=
  Free.cover_seed r39 (by decide) top62

set_option maxHeartbeats 0 in
abbrev top63 : Free.Cover 39 (Cert.seedSt 39 63) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,63),(2,38)] 0 0 32 0x314490af91a485fc942421e481216f53280878ad405fc8ea027e465014f1509087ab94c53d5ca629ea81216f16e98005fcf7fef9e8000003226f16e989f80f5eda8b6fc20000003111f15890a78a84843d50242de475010f005fc542421e511014f280809fa9d404fc9ca629e2cd017f27298a7803dd784b6bef8000003111f15c909f8ae484fd5ca629e2a1210f27298a78ae484fd21a62bea8d013f244809f8a84843c8d242fe4e9013f15c909f8ae484fc216f48698af8ae484fc0045d4beb4d38000001888fabd4c43cc9e2029e2f5310f56e989faa0485bc542421eadd313f57a9887800000044200100000032003bdf77619850000006243eadd313f56e989f86c92c443e1800dffffa6bfd8000003026f5509087800000300080000000032001b7d1fecfdb0000006243e1ae3b111f8a0404fc217f58080878bd4c43c35c76223f57a9887842fe10bf800000220400800000032000bff29e5d050000006243eadd313f53a80879394c53c59a02fe2cd311f57a9887a8bd5f18878a84843c000080000000000000190001afbbf6ecd0000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,63),(2,38)] 0 32 37 0x18ae484fd51242be19cfddf9ffab3f8000003024f34490afa9d404fca2a67973beffd2e76000000c89bc210f15090878607f7fbfbf8ede000000c88fc301fbf9effd73f000000644deb0d315f1509087a0fbdfbb6f2a898000003111f354090b7aa0485bca2a027e00bfa9d404fc31283d66505acc0000006441e10878a84843d1171d884fc300f9dffde5b1b000000644deaf5310f41fb9df3de59930000006223e8a1210f15890a78ac4853c542421e519010f5e987edbffd7ecbf8000003226f0857c20ffbf1fffc1ff0000006049e481216f0857c90242de1843561ab044868000003221f0857c215f3085fc1dc4f5fcb6374000001888f8a84843c562429e66a81216f1509087a224857c542421e51d014f56680b78ac405fc542421ea81216f164908f8a84843c300092849404810000006243eadd313f02ca797ba4e970000006223e10b7842de2a1210f23490bf8af405bc216f0c0bed5f7fa3cfc0000018127842de30d315f57298a781d8febfd6bad8000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,63),(2,38)] 0 37 43 0x19ac4853ccd0242de689215f33490bf9a24857c542421e689215f34090b791a485fcd1242be6f5114f37a88a7842ff2ff362bf1bfaa000000c447d172427e1337dbdee66e000000003126f3334090b79284843c57a02fe2a1210f0b6ecdbb76a5db800000181179194853c8d242fe469217f15090878a84843cde2229e18b7e67ddfb8b0fc38000003111f333334090b78421e1087991a485fc210f30843cdda229e681216f1efabd7765f970000006223e8a1210f345090878a84843d4fa42ac2e1fc5195c000000c49bc2bef377dee8fbd0000006049e469217f354490af91a485fc8ca429e469217f323490bf9a0485bd5ca629e98fb2fcae52dba000000c447ccd192423e662c9211f150908785190c04fe469217f08f0e787bc31e1c000001810f99a485fc216f57298a78dcdbbbfd63af8000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,63),(2,38)] 0 43 48 0x66669217f34090b79a24857c8d242fe689215f34490af91a485fcd0242de689215f35090879c34c57c217f33888a7e7fc9f8de4bee0000003111f3334490af99d484fc2fff1f77dfdebe000000604de469217f23290a791d484fcd42421e10879a84843ccd242fe1807dffbafefe70000003120f4366988fafbdefbca2ece0000003111f333490bf8b3405bc942421e681216f23490bf99d484fd24222be89215f37298a78a84843cdea621fbff77e19dbfa6000000c447cd172427e6610a78429e2a1210f33290a79994853ccd242fe481216f15090878a84843ccd242fe469217f0aa3851ca8e5470000001890f9a84843c215f34090b7842de665114f34090b7aa68ee3f84a2e8000003111f334090b78a84843ccd242fe669217f33490bf9a0485bcd0242de6c9016f34090b799ca4100b78a84843c542421e469217f54490afa6fe1b4b556bef0000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,63),(2,38)] 0 48 54 0xcd1242be6f5017f23490bf91a485fc8d242fe681216f15090879a84843cd42421e721114f33490bf9a24453c542421e2a1210f34488a7a26ffdef3486e060000003111f33334090b799a485fcd0242de689215f23490bf8270e1c2870a1c2000000c08bcd92423e685114f54288a7e6ddbe8ff67ed8000003111f35090879851904249ea89215f23490bf99a485fc1f3db7e3bedcf70000006049e681216f0a3208493ce32229e681216f34088a79c34c57cdba627fbf77fe53cba0e000000c447cccd62429e666a1210f33490bf9aa405fcd0242de6a1210f34a908f9a54847ccfa229e67d114f1fab5f57edd9b0000006223e1648c91d23a4000000003121f39088879c44457cd02229e252d317f1125926e010f28c80879be4057d25a62fe82d1117f437298af8221e00000c0000000000000c73b26a72e766d4000001813f9853fb1fdcfea000000000c487c91242be669217f3509087802de6a1210f33490bf8a84843cd42421e1807dfef9fafef8000003126f34090b7a4ffd6f3bf6f068000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,63),(2,38)] 0 54 58 0x1999a0485bcd0242de2a1210f23490bf85ff57daffd3fea000000c087c90242dea691d7f9cfdbadfb9000000604dea81216f085bc35866224f0c53c7ec7b5feb5d6c000001888f9ae484fcd62429e681216f354490af91a485fc942421e481216f15e80bf920485bc8ea427e465214f15090878a84843d5ca629eae5314f54090b78a324b108f8b74c4ff37af4d45b7e10000001888f9a2c4853c542421e681216f429676010f250908791a485fcd1242be689215f53a909f8a84843c2f3bb7a77edcef0000006049e469217f3df7bab096d7df0000006223e666889215f34090b785ff45f97ffa9bc000000c09bcd42421e6a1210f350908785fff7faff4bffe000000c09fc942421e469217f23490bf9a84843c35c76223f54090b7842de90d315f15890a7e788ba97d69af0000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,63),(2,38)] 0 58 62 0x3315c909faa24857c2fe7aff7ffcfdf000000604de889215f24090b7857795bbcfd9e7e000000c08fc210f15090878607f5fbfbf9ede000000c88fc301faf9effdf3f000000644deb0d315f1509087a4fbd7bb6f2e898000003111f33354090b79a0485bc59202de4a1210f23490bf85eff6efffdbfdc000000c09bc210f1509087a22e3b109f8601f2bffbcbe36000000c89bd5ea621e8bf72be7bcbb26000000c447d142421e66a1210f35890a7aa0485bc542421e919010f5e97ffd9f7dfeff78000003026f0a3feec7fff0ffc0000018127920485bc8d242fe481216f0ffbcefde7b6f3c000001911faa0485bc542421e610bfe3b89ebf96d6e8000003111f09e34849bcccd0242dea69217f54090b79a0485bd51242be2a1210f25090878b5405fc8d242fe469217f08386061c3870e000000181179224857c592423ea81216f58698afa8bd5f1887eb7944afd03eb8000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,63),(2,38)] 0 62 72 0x68a1210f25890a792c4853c214f45c909f8a84843f6def7dfd37c00000001888f9a4b4043c902029e109f8ba444fd1242bfbbf7fe7bdbf00000000c447cd172427e64b1214f15090878ae484fc90242de489215f24090b798ae484fc542421eada3fcff52f80000000c447cd50242dea81216f29880a7a4b4043c90242de489215f15c909f8b94c53f7dcdbdfba7f00000001888f8ac4853d50242de4b1214f290809f8a84843d51242be485013f1509087aa24857c300bbb7ffbdf50000000644dfbf7372bf9bfa0000000c447d172427e103040c18306000000003122f328e80878a84843c90242dea81216f1509087abd4c43f3f6ffdc7b7f40000001888f98a84843cc214f31509087eff5dfbfb6fee0000003111f35890a79a284843c542421ea7d2bf51bbdf7cbb6000000604de4b1214f23490bf9aa24857c8d242fe10a791a485fcc8d242fea81216f57298a7a63e8bf2b96b6e0000003111f33335890a7998a84843c542421e451d0c029e469217f0af0e787bc35e1c000001810fa9a485fc216f57298a78dccbbbfd6baf8000003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,63),(2,38)] 0 72 77 0xa84843c962429e2c9211f5ffbff7fec0000000006223e2b1214f0043ce7feffdffb4000000001888fa284843c962429e4b9213f4509087a284843c55a63ff76fff7a000000000c89bf7f8fedffb4000000001888f99474053c962429e229def7ff7bdb800000000c84ff3feffdfeb7000000001888f9a224857cc962429e68b1214f15c909febfddf9ff4b000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,63),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,63),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed63 : checkOwnerSeed 39 63 = true :=
  Free.cover_seed r39 (by decide) top63

set_option maxHeartbeats 0 in
abbrev top64 : Free.Cover 39 (Cert.seedSt 39 64) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,64),(2,38)] 0 0 33 0x166908f8a94843c54a421e4cd211f15290878407cdfefbbbcf4000000c093c8da42fe62a5210f402f5f6efcdf2c0000006223e1af3d111f8b34847c99a423e100ebb77dbaedd0000003021f115c80bf9334847c9ea029e00878a94843c54a421e10af8b34847c54a421e03ef59e70365c000000c447cc57a427e2cd211f0043c57a427e2ed013f27298a7ac34c57c216f48698af803abf7faae4f0000003111f15a90a78ad4853c9ca629e2a5210f54290b78b34847d4da42fe489014f23e80a791e404fc8da42feaed013f27480a78b34847c54a421e4e5314f0df25809bc011b236e616b8000001888f8b34847d5ba627e2a5210f56e989f91b485fc010f266988f93f4053d5ba627e10bf8000008010020000000320014dcbd5d7b20000006243eaf5310f085fd522027e485013f24290b788ac14043c217f570809fab74c4fc56a429e0000000400000000000c8001f7b4647ee0000001890f8bd4c43d5ba627eadd313f27298a788ae405fc9ea029eae1013f15c80bfab74c4fd0000000014008000000190003db69c4bcc0000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,64),(2,38)] 0 33 39 0xad4853cc56a429e2b5214f152908791b485fc8da42fe46d217f166908f8a94843c59a423e2e1114f33b7fef5d8f3c0000006223e2bd213f15e909f8a94843c94a421e2e1017f23690bf9234857c59a423e46d217f15290878603e57f5ff2c2c000000c89bd0ebdfbbba35cf0000001888f9842be62d121ff7f77d6dbfe000000604fe10afa9e4043c215f0c17ceffef269d80000019137ac54c018e7bffc20c80000019137842be3aafe9fbbb76c000000c447d50a42de2a5210f552908791b485fcc8da42fe91d010f54290b78b34847c59a423e2a5210f57298a787d3fa3bea6cf0000003111f085bc59a423e610b7842de2cd211f15290878b34847c216f085bc9fa029e2a5210f085bc216f0c07dfb7efd3a78000001911f82a3ad6eaea5f0000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,64),(2,38)] 0 39 43 0x31529087aa1485bd50a42de2cd211f24690af8b34847c8f2427e1087aa1485bc59a423e685216f1529087ddfae37de0fd70000003111f0843c210f30843cc59a423e10879334847c3e7f7ffdbcdefe000000644de10878421e177fbfaffe6fff0000003026f0843c8da42fe6f1114f37888a78421e1087c97bf365e0fc60000003111f3335a90a7999b485fc8e11b8047c94a421e108f9a34857c25732b9d5c4ae60000006043e2cd211f15e980fbfffde2f5f0000003226f37688a7a4fabef1ee8fcb0000003111f466908f9a234857d16a429e685216f15290878b34847c27fb6aff7d1fee0000006049ea85216f23690bf914649009f8b34847c59a423e91d010f24690af8b34847cd1a42be1f7bb7fdaecbdd0000003027f0843c8da42fe46d217f0857c5ea603a9fbef73f7c000000c483c59a423e1803afdfff4fb70000003120f15a90a7d9795163005c60000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,64),(2,38)] 0 43 48 0xd19a423e6679213f323690bf999e484fcd4a421e2a5210f38698afd5fbdf79e6f970000003111f30fefdebf76f5fb800000191179234857c27ce6027f2529087ab8405fca3a021e2cd211f166908f9b34847cd9a423e2a5210f0c03dffdf7b7eb800000189079ad4853effdebb16770f0000001888f9999b485fd4d2429e68d215f43987a010f33490a78423e469214f166908f91a4853ccd2429e2a5210f4085fedfd578f365ec8000001888f9857fe2bfdafa000000000c49bccccd0a42dea8d215f005fcd0a42de108fa474043c59a423e46d217f0b7f95eff4b5fe800000181278b34847cdfa229e6e5314f37337e3645fae0000006223e68a5210f345a90a799a34857ccd1a42be685216f25290878b34847cc59a423e62cd211f34290b79a1485bcdf2229e2a5210f57a9887a10dada3fcaa590000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,64),(2,38)] 0 48 53 0x66cd211f35290879b34847cd4a421e685216f352908791b485fcd9a423e0ffeb6fbd6cffa0000003024f35290879b34847cd0a229e2b5214fbfe7de5191fbc0000006223e108f9c64453c211f0847cd4a421e6a5210f0beb5ffc6ff7ad800000181278423e108f9a94843cd0a42de46d217f34290b78423e6a5210f34088a7a0423f75ef6d2712f30000000c447cccc51a42be6cd211f34290b79a9405fcd9a423e88d215f34290b79c54453cdfd5787f77ef8000001888f9a94843cd6a429e711114f3366908f8b34847cd4a421e646d217f38e808791b485fcd0a42de11dfb7ff3babef0000003126f366908f842de2a5210f38888a7a0a94843e6acefb0f75260000001888fa294843cccd9a423e650d114f35290879b34847cd1a42be6d9016f0047cd4a421e6cd211f366908f9b34847cd9a423e66cd211f33a88a7c338ef53aaed90000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,64),(2,38)] 0 53 58 0xcd9a423e685216f34290b79334847c59a423e14689123468d1a0000003022f23690bf98629e97debcddf9bf58000000c447cccc2dde7b3bdf577a0000006049e6cd211f166908f83efcfedfbfbbf4000000c093ce3a021e46d217f166908f83df6f6fffbafec000000c09bc210f23690bf8b34847c215f166908f8b34847c54a421f67ef49e70365c000000c447ccd9a423e6668d215f166908f8b34847d14a421e68d215f0a0e45c1cc9039800000189279a34857c216f0c07c76fe3b7e18000001891f9ebabd7faae5f0000003111f35a90a79a34857cd6a429e2cd211f366908f9a94843cd6202fe685216f366908f91b485fcd9a423e2a5210f37298a7d7795e77eeadb0000003111f45e909f999b34847cd9a423e6a5210f366908f91b485fc011f34690af9a1485bc54a421e6cd211f34488a7a0fea6e5eaebdd0000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,64),(2,38)] 0 58 63 0x35a90a799ad4853d19a423e2a5210f23690bf91b485fc8da42fe2cd211f15290878b34847c56a429f676bfdebb3e78000000c447cd52229e6bd213f166908f8a94843c94a421e22e8dc02de46d217f24690af8b34847c8da42fe2a5210f0c07cafebfe78580000019137a5d7b777746f9e0000003111f333166908f98b44bffddddf5b7ff8000001813f91b485fc59202de46d217f05bf5dff7b76bf8000001813786034affd772b5c000000c49bd5ba627e7aaee9fbbbf6c000000c447cd9a423e66bd213f3166908f8b34847c59a423e1737b5e6feecdf0000003024f0843c54a421e10afaa1485bcd5ea621f4f667dff8b36c000000c447cccd9a423e69d114f3166908f8b34847cd4a421e2cd211f23690bf8b34847c2a542952a54a940000006045e2a5210f166908faa1485bc216f0c07df37efd3e78000001911fcea3ad6eaea5f0000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,64),(2,38)] 0 63 73 0x68cd211f25080a799d3fbdf7feef000000003111f30fefdebf7ef5c00000001911792d4853c94a421e4b5214f25a90a78b34847c59a423e2cd211f166908fddfbd767cee000000003111f325a90a79274053d262021e108f92d4853c59a423e2cd211fbdf75ebdd9f800000006223e68bd213f152908792d4853c016f28680a78429e2cd211f0c03dbfebff7a0000000191379f3bbf7b6efc00000003111f345290879a2d4853c57a427e88d215f2529087998b34847c54a421e4aebedffabf40000000c447cc54a421e2cd211f23c909fa234857d50a42de2cd211f166908fdddbff7de8fd80000003111f466908fa334847c59a423e2cd211f166908f87cfafffb79bdf0000000c89bc96a429e4b5214f0bbf5fd7ff77fe0000001813798ad4853e6f5fbb2f77ea0000001888f999ad4853cd4da42fe2a5017f24e808f8423e16bd3af5ebc7ae0000003022f095c8ae75732b90000001810f8b34847c56a429e2bd213f49f47de3dd9f940000006223e68cd211f3466908f8b34847d11a42be2a5210f166908f8b34847c99a423e452114029e2cd211f0047c8da42fea6d217f15290878a94843c54a421e2a5210f15a90a79e81ba1eae75e0000003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,64),(2,38)] 0 73 77 0x45e909f992d4853ccffdffb7f70000000001888f99b555088f9a334847c58202fe521014f45e909fcefbfe7feec000000003111f45290878b34847d17a427e8a5210f25e909f98023eacd211f166908fd3b9ef5feae000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,64),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,64),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed64 : checkOwnerSeed 39 64 = true :=
  Free.cover_seed r39 (by decide) top64

set_option maxHeartbeats 0 in
abbrev top65 : Free.Cover 39 (Cert.seedSt 39 65) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,65),(2,38)] 0 0 34 0xaa4843d5ba60fcff7effbd78000000c88fc3607e223f004fcc93a423e00bf802fe471217f315490878aa4843c217f0765f95cbda740000006223ea89216f15c90a78aa4843c8e242fe101d6def6f6b3a0000003021f274808f93c404fc216f0c01bffddff6cb0000001911f8163faff5eeb60000003111f33160909fa9c485fc552421e489216f15490878aa4843c582427e291215f15490878056beefdeb160000003111f34490b78aa4843c552421e2a9210f28698af8b94c53c9ca629ea71010f005fc9c2023e4e9013f17298a78060daddd6fae0000003111f54890afa434c57c902029e2a9210f27c80a78421e2a9210f0da278887d61a62be90d315f15490878037eedbcea260000003111f56e989f842feaf5310f085fd44400bbdbfff7f500000019887ab74c4fc552421e10bf842fe4f9014f085bd5ba627e10bf8000000000800000000320005d4bebcd700000006243eaf5310f56e989f8aa4843c9ca629ea75010f27a809f93c404fc9e2029e2a9210f085fc0008000000000000001900027e3f96fb80000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,65),(2,38)] 0 34 39 0x354490b7a244857c552421e891215f454908792a4843c91242de471217f24490b78aa4843c3016df7bfc8d3c000000624de18077efdfbe7ee0000003222f45fe6c57e3cf540000006223e610af842be10af946404fc8fa027e189f6fffdd2bde0000003026f0843c552421e1b03f111f84069eb2d7d24a8000000c493c215f15490879f73be7bcab260000003111f15c90a7aa2485bc552421e471217f24890af92a4843cd51242de2a9210f1549087aaa4843c582603d7ffebfb758000000c88fc5ba627e2fdedbbb79070000000c447c552421e291215f24680a7842de471217f23690a78a44857d552421e10878aa4843c552421e671217f0c0ebb7bf9f5560000001913786c0fc447e10b786f7bef28aa380000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,65),(2,38)] 0 39 43 0x1998ae4853d0e242fea89216f09bfbeb7ff56ff000000181279244857c93a423e1a7f76ffb4eeec0000003226f0843cdea229e6f5114f36edf47f99f6c0000006223e6671217f155c6e214f25490879274047c92242be47d013f23890bfaa44857c8e242fea89216f37888a79b94c53dffbbf0ce97d30000001888fa2e4853cc552421ea89216f35c90a78aa4843c552421e291215f54490b785f7dfa7ffebbf8000000c09fc5ba35f9fe3beab7f8000000c09bd52242bea91215f23890bf84ff5ffff9eaff8000000c09bc8e242fe6ed1bfcdb7fbb4ff40000006049e91d215f4890af91c485fc52242be2a9210f0c0fad77dfd2cf000000189078aa4843cd2242beaf5310f4164ed87c341200000006223e2c1213f468908f8b44847cc5a2423ea89216f268908f8023e2d1211f24490b791f484fc8da429ea91215f168908f8602d2f1f6f1a58000000c09bc5a2423ea89216f456e989f9bd7b6a2dcf080000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,65),(2,38)] 0 43 48 0x344890af999aa4843c552421e45251c2dfdf5bf7eb7f8000000c093c8e242fe16e76fdcddeb9e0000003024f085bc203e57fabfd57c0000006243edcdbbbf57baf8000000c447cc214f35490879a2485bccda429e66d214f24e808f99b4853c952421e47d013f23690a79a2485bcdf7baf096d7df0000001888f84b5de8ffd68000000000c49bcd2242be671217f34080879a44857cd2242be471217f33890bf8aa4843cd52421e18137ff7e7efae0000003120f34490b79a44857dffade77af60d0000001888f8b0484fd11a278847cccd1242de471217f34890af9aa4843c3ffedfff67dfb40000006447e46d214f34490b791c485fcd1242de689216f15490879bf4453cce242fe6fd114f33eefdc505e1c0000006223e8a9210f345490878ae4853cd1242de6a9210f0fffb7fd7ef76f000000191379a44857c45eb7805fc91242de471217f24490b79a2485bcd2242be610bf8ee27afe5e5ba0000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,65),(2,38)] 0 48 53 0x3333890bf9a2485bc2ffecf66ffdfbc000000624de6a9210f24890af91c485fcd1242de69d211f1549087842fe2a9210f3fe4fc7f2df700000006223e66689216f35490879aa4843cc8e242fe46d214f335490878aa4843cd1242def7d5eb3b7bcb8000000c447cd72429e666a9210f53890bf9aa4843cd1242de689216f23890bf9a2485bc4981f884fc8e242fe691215f0a29f8493d52242be6a9210f38a88a7b7b5d62dc0f9e0000003111f3549087985775bbbdddaee8000000c487cd52421e701011f23890bf85775bbbdd5aee8000000c487cd1242de471217f135c6e214f0d81f888fd51242de6a9210f154908799c485fdfbbff29e55070000001888f8427e666b9214f35c90a79aa4843d4fa427e689216f3549087948404fcd52421e6a9210f23890bf99f484fc8fa427e10af9a2485bc216f1549087a29a3b8fb168ba0000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,65),(2,38)] 0 53 58 0x6731114f35c90a79aa4843c8e242fe15bd6d6f6f6b7a0000003021f34890af83b9dbd73f7ae78000000c093c216f0d71b8893c3006fef77fdbac0000006447efd8fcbfd7bad8000000c447cd72429e66691215f53890bf9aa4843c91242de471217f35490878aa4843c52242be2a9210f7ead75dfbd66c0000006223e666a9210f334490b79aa4843cd52421e66a9210f23890bf9a2485bc27f63fb9fdcfec0000006243e471217f34888a7adb1bcef46fbe0000003111f335c90a7a244857ca02023e689216f077fbbf7fef777000000181378421e689216f0806863631b10d0000001890f860fdffbef3b9f8000000c89bc3607e223f15490878aa4843df7bf76de75130000001888f9999a44857cd72429e8889315f689e211f35490879aa4843d51242de0dff5fb7fbe7fe0000003024f05bfbfb3f7f6fe000000181279aa4843c8e242fe6a9210f34490b7842de689114f15c90a79e22ea5f5e6bc0000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,65),(2,38)] 0 58 62 0x66689216f34490b7aa44857c952421e47d013f0b4fb3ffee97ef000000181378421e2a9210f154908786c0fc447e101526beb4c7960000003124f15490878aa4843dfb99f3de55930000001888f9a94453cc582427e64a9210f23890bf9a2485bc8e242fe471217f23890bf91c485fcd1242de2a9210f53890bf91c485fd1d7bdf776118d0000001888f99a84453cd2242be17df7cefffeefe0000003027f390808791c485fc8da429e891215f35490878421e2a9210f23890bf99c485fc303ae9efe7d558000000644de1b03f111f8bd4c43df7bcf794559c0000001888f9ae4853ccd3a229e6a9210f166920c10648324180000003121f14607e213f290809f99274847ce5a02fe46d214f23890bf98aa4843c552421e10bf8fb2ecae5edba0000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,65),(2,38)] 0 62 68 0x6689216f25c90a792e4853c92242be1bfd76fff5eee80000003226f168908f98ae4853dfabfd3fee7d80000001888f9a9c485fc572429e4a1011f24e808f92e4853c8fa027e471217f54890af91c485fc572429e2e5314f17298a7bfe77e19dafa40000003111f160909f9ae4853c582427e6491215f54490b7aaa4843c93a023e491215f24490b791f484fc8da429ea91215f154908788b33918103acca0e5980000003220f54490b7aa2485bd15ba627e6f4eda8b7bc20000000c447cccd51242de2b9214f54497fe5f78afeebc0000003126f15490879a2485bcc65b2805fc952421e521013f1549087922485bc8e242fe2a9210f1549087842be291215f58a98175cdf75efb80000003126f1549087aa2485bd5c2707f8f15a0000001888f9ae4853ccd1242de891215f1549087a244857cd52421e4a9210f24490b791c485fc91242de2a9210f0c0f83effbb7970000001813788b44f108fa2ff262bf1efaa0000003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,65),(2,38)] 0 68 77 0x610a79bff7fefede0000000003111f325c90a7a2a4843cffbff7fef4000000001888f9aa4843c972429e00878b0484fc572429ebfdffb7f7a000000000c447c582427e8a9210f160909fa2a4843c972429e4c1213f3160909fb5a3feffd6e000000003111f344890af8b0484fc93a029e2d5017f15c90a7b3f6eeffdef000000003111f315c90a792c404fc91242de931010f25c90a79444053c013f15490878ae4853c582427ef3ddf94b6be00000000c447c582427e4a5014f25c90a79494043d152421e2c1213f15c90a7842de180f6fffb7ef800000003223f7def7ddfbd1000000006223e2c1213f082810a142840000000018917991f4053c91242de489216f15c90a7aaa4843cfbbff71ef7d00000001888fa2a4843d152421e2b9214f15c90a7aa2485bd4fa4fedafffdfbf40000000c09bd52242be4b9214f24490b7922485bc44bfdbdffdef7e80000001909f9aea27aff5efb00000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,65),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,65),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed65 : checkOwnerSeed 39 65 = true :=
  Free.cover_seed r39 (by decide) top65

set_option maxHeartbeats 0 in
abbrev top66 : Free.Cover 39 (Cert.seedSt 39 66) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,66),(2,38)] 0 0 35 0x15e90a79254857c8ea42fe475217f28680878421e2ad210f156908786c504447e181cfbffffa8740000003226f15690878ab4843c55a421e1ebff3de59030000000c447cc92a42be009f9474053c91a42dea71014f28080a7abd404fc55a421ea95215f0c1f5fdfeff4be000000191379c34c57d5ba627e07bdf674d2dc0000000c447c58a427e28d216f53a90bf8ab4843c013f14a90af9284047c203dbf3ff7c7780000006049e505010f15690878b1484fc55a421e2c5213f02d9d8ff51e580000006223ea8d216f54690b79254053c55a421e481014f48a808793f4053d5da027e2ad210f54690b7842de180cdff9bbef140000003024f17298a780eb79deae1540000003111f31569087aa3485bc9ca629e2ad210f27298a78ab4843c59202de4f5013f24690b79354047d61a62be2e5314f0d79c8893c003f2f7547a60000001888f8ab4843c017f085fc8e2029e610bf842feb0d315f005ff3bb7cce80000006223eadd313f15e90a79214053d512027e4e5314f56e989f8af4853c00011003046000000019000dd99e9e4380000003121f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,66),(2,38)] 0 35 41 0x198b1484fcc8ea42fe8ad210f0bff4fdfffd79e000000181378b54847cd1a42de61b141111f8423ea8d216f0843cd1a42de2ad210f1ec1e8ff356f80000006223e8c5213f15e90a78ab4843cc91a42de481213f25690879a3485bc55a421e2ad210f7bddfbcb796f80000006223e2ad210f34690b7842be10af8ab4843ca42027e10af842be10af91d485fc215f084c193264c19200000018117842be10af9a3485bc303c14cd7808980000006441e475217f7f8dc8fa10eb80000006223ea8d216f54690b78ab4843c92a42be475217f087f7defffb5fe00000018127aa0404fc92a42be1087aa3485bc55a421e68d216f15690879fe38df78ab5c0000003111f3085bc55a421e18fe7e7bffedfc0000003226f085bc4d8a0884fc216f24880a7842de2ad210f085bcd4ea42fe10b78ab4843c201d9ffbcddb38000000604de10b78b44f96eacd540000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,66),(2,38)] 0 41 45 0x57a429e2c5213f34690b799d405fc210f23a90bf8ab4843ccea42fe695215f37e88a7f9ef7dff9666c0000003111f0843d51a42de675217f24a90af85eb97af5e397a0000000c08bca42027e495215f0843d4e2429e48d216f087f7abe78f7f4000000189378421e10878a3141109f99d485fd51a42de2b1307deff9f3ded8000000624de6f9114ffbdea36a2c0e80000006223e62ad210f34690b79a3485bcd1a42de68d216f290809f91c4853c55a421eaf5307cef1ffdde380000006241e6f5114fdfd98bfb5deb80000006223e8bd214f14a90afaa3485bc57a429e495215f08400102040010000000181179a3485bd12a42bea8d216f54690b79214043c3efdef3ffcdfd8000000604de895215f44a90af8b5405fcd02027e51d010f23a90bf9ae4efe7ffff5b5fe0000001813791d485fc33fdbfebfed378000000644de105abcab77056c0000003024f15690878c04c1f5737ffa62e000000189078ab4843d5e2229e18b7954b1983168500000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,66),(2,38)] 0 45 50 0x3356908799d405fcd02427e68d216f240909f91d485fc2a7dd3fe97d4f80000006243e681213f3084ffef77e52db79e0000001888f999254857cd5a421e521013f44a90af9ab4843c902427e671214f35690879a3485bc55a421e68d216f34690b7842fedfbde706fb850000000c447ccccea42fe68d216f290809f91c4853c8e2429e0f0e1c3850e1c00000003022f33890a7842be671114f38698afeee5fdecbc76c0000003111f334690b786c504447e17f47fabed4fe80000003021f540809f9474043c2a9cd4f68795380000006043e475217f23a90bf9ab4843ce0a229e2c5213f1569087efefedb2a2f1c0000003111f3334690b79a3485bcd1a42de675217f33a90bf9ab4843c27fddeffebdff80000006049e1772fb9fd4eee40000003021f34690b7aab4843c8ea42fe0d7cffddf2ebfc0000003026f0843c55a421e68d216f337298a7dcc4b47e18f6c0000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,66),(2,38)] 0 50 55 0xd5a421e6c9016f280808f91c4853ccd5a421e68d216f0c1f76f7f7f6ac0000001913786c504447fffbfe376f99d0000000c447d12a42be6a1211f34690b78377bfecfff9df0000000c093ca42027e6a1211f35690879a84847c2ffdafcfb7df58000000624de108799d485fcd42423e721114f34690b79a24453fef6ec8f4f21e0000001888f9ab4843cd7a429e668d216f34690b7948404fc8ea42fe0cfedf9bdbe3f80000003024f35690879b54847c215f34690b79a14453e773fa5fd53b60000001888f99a3485bcd5a421e6ad210f342808782feb7f73fb9fd0000000c087c8ea42fe681013f38e808782fe9f9f5bf3fb0000000c093cd5a421e6ad210f33a90bf9a3485bc217f7bdbb3257cae80000006223e6bd214f3335e90a79a3485bcd1a42de68d216f33a90bfa48404fcd5a421e6ad210f35690878a34bf35fff7fe6be00000018937842de183edffebfef3c0000003126f33e88a7ee0de4ebbcd6c0000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,66),(2,38)] 0 55 60 0x35e90a79254857c8ea42fe475217f24a90af8421e68d216f34690b786c504447e68d216f0c0e7cffffd4ba000000191378ab4843c55a421e2ad210fff5fb9ef2c8180000006223e66495215f290809f92b4843c91a42dea71214f23a90bf9ab4843c8ea42fe895215f0cff5f5feff4be000000191378ab4c1f6f7b7ed6b60000001890786d544443ea8d216f7bdedb3a696e00000006223e6ad210f24690b799d485fcd5a421e521013f44a90af9284047c35e72224f23a90bf9b54847c55a421e2ad210f38698afff6ce47fa8f6c0000003111f344a90af8af4853ccea42fe0efefb9fff6bfc0000003024f356908791d485fce3a021e475217f079f6ed3fdd67e00000018127842de695114f162909fbeafb8babed3c0000003111f334a90af9af4853cd5a421e6ad210f33569087aa3485bc8ea42fe6ad210f356908791d485fcd5a421e68d216f09d3274e9d12740000001891791d485fc55a421e691114f1569087ca07e5eea8f4c0000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,66),(2,38)] 0 60 64 0xc58a427e895215f1569087948404fc91a42de295215f256908791d485fc25ccae75738b980000006043ea8d216f1569087842de2ad210f15690879a3485bdef2bec3df08e0000001888f8ab4843d51a42de475217f1569087948404fc91a42de4a1011f24a90af91d485fc8ea42fe14982264c983240000003022f54690b7a254857cd1a42de42207bbdefffbdf0000000cc53c8ea42ffff1b91f423d70000000c447c57a429ea8d216f15690878ab4843c27ad4ebd7ad5e80000006045e2d5017f540809f9c74043c2f3d6de7ef9cf80000006049e14fef7fbf9effc0000003026f23a90bf860fb17d7bfb460000000c89bc57a429ffe34f78cbbde0000000c447cccd5a421e6ad210f17297f0737fbfe3e40000003126f34690b79a54857c95a421e521013f250908f92b4843c8ea42fe6a75217f23a90bf8ab4843c301d97fbcddb38000000604de10bfdb44b96eacf540000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,66),(2,38)] 0 64 72 0x44a90af992f4853c97a429e009f8ab4843c58a427ea8d216f15e90a78b1484fc55a421fd7bff69c8bc00000000c447c57a429e531014f0b737fef7ff5e000000018127923485bd55a421e2ad210f0843c55a421e2bd214f3fddf68ff31e800000006223e2bd214f162909f802fe2ad210f54690b7aa54857fcb7feffdf3b00000001888faa3485bc57a429e00bf85ea97af5eb9780000000c08bca42027e52d010f0853c91a42de6ad210f15e90a78af4853c59a60eb7fd7ffb4c0000000c89bfed7b8de9b5b80000001888f98ab4843c57a429ea8d216f15e90a792b4843ca42027e10a78ab4843c307977f575dee0000000604de2bd214fdf998bfb7deb00000006223e662c5213f3456908785ff87effffbcf0000000c09bc55a421ea8d216f30d8a0888fc942423ea8d216f0843c5aa423ea8d216f15690878f60f47f9ab7c0000003111f462909f8af4853c55a421e648d216f390808792b4843d51a42de2ad210f1569087bdeafde5beb7c0000003111f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,66),(2,38)] 0 72 77 0xc010f31569087bfeffd7fbc0000000003111f162909f92f4853c60a027e2c5213f9fdffbf77d0000000006223e00bf8b1484fdbac8447cc010f25e90a7948404fca22027e6dfbde77efb800000000c447cc58a427e009f943404fc2628978dc45400000000624de10afebedfdefbe7000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,66),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,66),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed66 : checkOwnerSeed 39 66 = true :=
  Free.cover_seed r39 (by decide) top66

set_option maxHeartbeats 0 in
abbrev top67 : Free.Cover 39 (Cert.seedSt 39 67) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,67),(2,38)] 0 0 35 0x215f0c2effdffed54000000019137861d7efdfbf3a80000000c88bc215f0857c014f5140fbbf6fffddd0000000602fe521013f0857d242021e4f9013f5589087860e7dffffd8ba0000000c89bc562421e052fc6ddf2b60000000c447c215f23c90bf9254053ca3a029e210af9404053c592427e10af860f7defbef39e0000000c88fd52242de10af91e485fc1efcdcdaf6080000001888f9842be10af927404fc215f0857c215f0857c5d24077b3ffdfbee0000000c09fc215f080420129001480000001811f815778e76eeb80000003111f15890878ac4843c215f24e809f8027e10af842be4f9013f0843c5581d8853c562421e0327e3f4fba60000000c447c315f0c57c215f0857c315f1005fc315f0857c562421e18af801b6be778ee80000003111f53c90bf8ac4843c315f17298a7862be00a7842be2a5211f10857c4315f27480a78ac4843c5ca629e10bf801462fa786e00000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,67),(2,38)] 0 35 42 0x592427e6479217f158908791e485fc962421e10af8b64847ccd2242de2b1210f58a9875ffdfef6af80000003226f0857f6efe5ed2976c0000001888f842be610af842be1b03b1127842be10af87253c047e4a5211f0857c215f085bc309b7f52fb14f0000000644de10bff61ceaf77aae80000003111f30857c215f0857d52242de10af842be10af94c4053c562421e4a5211f0857ca0a023e479217f1589087842bea91216f085bc562421e1805fffef3cbe80000003226f0857fd09d11ebc1700000001888f998ac4843c267b6fcfedc9f00000006049e10af924485bca02023e10af924485bc215f0857c215f0857d5ef3daf3d3380000001888f842de2b1210f085bc216f5428087842be10af8ac4843c215f0857c315f3fb713f6fd5a00000006223e62c1214f0857c215f0857c215f24890b793e404fc562421e10af842be180dfbf7efcd980000003222f17298a785c37bff7e4880000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,67),(2,38)] 0 42 47 0x691216f335890879a4485bc8f242fe691216f34890b79c14453c215f38288a7ffdfdbde52e380000003111f30857c215f0857c215f0857c2feaff77eb9fd00000006043e10af842be10b79c04453c217ffb86d6eefd5d00000006223e610af8b04853c210f0857c210f0857ccf242fe61087924485bc215f34890b7aa4485bc210f54890b78421e10b79bf4453c217f6998f26e705d00000006223e2c1214f30857c3dbbf77ffb57f0000000644de2e5017f0857c215f0857c36486223f05fcefbfdaf3dc000000181378421e10af842bea91216f0857cdf2229fe776e7a81b9c0000000c447c5da229e305110f077ef5effe34000000001812f90b74053c116f182888783ff3ff599abfc0000000c09fc60a221e4b1015f27a88af88883053c045e725010f27a88af8c14443c460a221e6f9015f05faf7efdf377c0000001811f9bd4457c43152a54a9502500000006247e18b78b74c53c8316f36e889780c89daa009100000003017f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,67),(2,38)] 0 47 53 0x42be2b1210f0857c215f35890879bb405fc58202fe6a5211f0857c2bdb7773eecf700000006049e6b1210f0857cd2242de6691216f0c57fbee2c57a67640000001888f99ac4843c215f06fefb5eff63fc00000018127842be1464109278421e479217f358908799c64453efe6fded8b75c0000001888f9842be6610af842be6b1210f0857c1dfbefbdfdd7f00000006049e6a5211f0857c215f0857c562421e691216f083ee7ff3ff17c0000001890f842bed91fc2bdea2e0000000c447c592427e10af842be10af842be691216f0857ca62029e2b1210f0857cd2242de6b1210f35890879a4485bccf242fe1b653110f8ac4843c315fe715c6eaf85900000006223e10af99d4453c215f37280bf842be675114f0857c24fba7fd2fc9f00000006243e1087842be10af842be675214fffbb34d66dc700000006223e2c9213f316090a79ac4843c215f16a80b78b0405fc215f0857c215f34890b79ac4843ce12229e18afabdebbb83ecf00000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,67),(2,38)] 0 53 59 0x334e88a7842be479217f17280bf851d0c049e501011f0857cd62421e479217f0857c30fbed7df79cf00000006447e691216f0857c315f9fbf1736bd9200000006223e6610af9b04853cc215f0857ca62229e531114f34890b794c4453ce62229e10af9cc4453ce62229e08a78229e183dff5dffee380000003120f0453c114f2aaea1fe2d8300000006223e66b1210f3589087842be10af842be10af842be1087841f7f6fe3fbbe0000000c49bcd2a229f7f27e3f4fbae0000000c447cc215f0857c215f0857c215f09fa8809fc90a027e10af827f6fc7edf9fc0000000c093c215f358908784187fc7fe3bb00000000c487fd8db4f3bc77c0000001888f99842be610af842be679217f3589087842be691216f0857ca62029e10af91d4053c215f30857cd2242de6b1210f3589087842fe98518be9e1ba0000000c447cc215f0857ce02023e10af842be10af91e485fcd2242de2b1210f0857c8f242fe18afefdffa5a1ee280000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,67),(2,38)] 0 59 64 0x66b1114f3156076214f34890b78b9405fc215f005fc2f7bb7fb5fdbf0000000604fe4220200804010080000000c7fac6ff7ad7ec00000018127842be10af8b248268fff57c71c00000018937842be10af860076fdfbf3ec0000000c88be6ee6cef3f4280000001888f98bb405fc8f242fe2c5017f218482013f09fef6dfb3f7fc00000018137842be10af8ac4843f7ef7d9bbf71c0000001888f99a4485bc562421ea91216f1589087aa14043c215f0857c562421e10af842be18afdfdb09fb7eed00000003111f3335288a7842be10af842be10af924485bc2cfb779feed3f00000006049e2b1210f0857c215f0c06fdfbf7e7cc000000191178b94c53dae19dffbf3440000001888f842be10af85c75e7ef3f3800000000c487cd42229e10af842be531014f0bfa7edbfed7f40000001810f948404fc215f390808786ff797ffdfbf20000000c09bcd62421e19b9f5ffff63e80000003226f31589087b94bd1b77cad80000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,67),(2,38)] 0 64 71 0x857c215f0857c2fcaff77fb9f800000006043e10af85eb33f5d9fae00000000c08fc582429ffb4fafddfbb00000000c447c215f16090a7842be10af8ac4843cca42027e491216f54890b78b04853c216f3e89bf3eef95c00000006223e2c1214f30857c5589e8bfcf1ffbe37f0000000181278b9405fc215f0857c215f26090a784fa717df8bafc0000000c08fc210f0857c215f0857c582429e10aff99db9ea06e700000003111f164909f991e485fc562421e479217f2589087842be2b1210f354890b791e485fc562421e10686f605bc4d80000003126f0857f6e7e5ed2976c0000001888f842be610af842be17f9175fefe6680000003126f0857c215f0e4a7808fc94a423e10af842be10af842de184d3fa97d8a780000003226f085ffb0a757bbd5740000001888f9842be10af842be691216f0857c215f29880a78ac4843c94a423e10af8b2405fc8f242fe2b1210f0857d52242de10b78ac4843c300b7ffde7d7d0000000644de10affa13a23d7a2e00000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,67),(2,38)] 0 71 77 0x1304853c215f0857c210f7fbff7f67c0000000006223e4c9213f0857c982429e77f7fc7fdfa000000000c447c592427e10af842be10af8802fe4c9213f16090a78ac4843f1cdf1febf6000000001888f9304853c5ca02fe2c1214f004fc014f164909f8421e10aff7dfbb6b36e000000003111f164909f8b2484fd16a027e10af8bb405fc982429eab1210f16090a78ac4843c592427fab7aeefdfa000000000c447cc562421e2c1214f54890b79fddffbdf76e800000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,67),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,67),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed67 : checkOwnerSeed 39 67 = true :=
  Free.cover_seed r39 (by decide) top67

set_option maxHeartbeats 0 in
abbrev top68 : Free.Cover 39 (Cert.seedSt 39 68) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,68),(2,38)] 0 0 36 0xa74857c56a421ea9d215f250809faa74857ca42027e495216f57e809f9274857c8fa42fea95216f085fc7d578f76d6c80000001888f8b14853c56a421e4a1013f24680a7888b3484fc59a02fe187b7fff6feee00000003024f27e80a78ad4843c36eaa221f16290a7873ef68c9ece00000003111f315a90878ad4843c014f16880b78421e2b5210f15a9087842be6a95216f0337effc59a600000006223ea95216f15a90878606ffdebfe9ec0000000c89bc3037f3dfffcf60000000644de489014f244809f9414053c9ea027e4f1013f15a90878b3484fc56a421e2b5210f037e6cbd3d8400000006223e2b5210f14e90af8a74857c92a42de491014f085fc217f17e809fabd404fcc217f011deaf57db200000006223e2c5214f17298a78a8404fc55fa027e4fd014f005fc216f18698af802bf7faae5e00000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,68),(2,38)] 0 36 42 0x34a90b79a74857c56a421e2b5210f246808785b66eddbb52ec0000000c08bc96a421e2dd017f24a90b78ad4843c8fa42fea95216f085fff5372f5796e80000001888f98b14853cc2ff777ffee5fe00000006049e47d217f294809fa494043c16f4fedf9f5be00000006049e2dd211f0c4dbd7f4f9678000000189378ad4843f55fd3f7756d80000001888f842be695216f34a90b7842be10af914a51009f9404047c215f0843c215f34a90b7842be695216f15a9087dfae37de0cd700000003111f30875efcefdf1d8000000181278a74857c93a029e1ca51011f842de489013f085bc26f7f7feddcfe0000000604de10b7842de10b7842de10b786cd14447e2b5210f3f7acf38382e00000006223e62b5210f16290a78ad4843c58a429e47d217f15a90879234043c56a421e495216f29480a78b7405fc8fa42fe505014f16e908f8ad4843c56a421e2b5210f16290a7883ba1eae61e00000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,68),(2,38)] 0 42 46 0x344e90af99f485fcd2a42de1087925485bcd02021e695216f0843dfd578ff3f6f80000001888f8b3484fcd2a42de695216f24a90b78ad4843c3627a224f23e90bf98ad4843c56a421fdebeddf8fb580000000c447d13a42be2cd213f0d9a2888fd13a42be67d217f15a908799f485fcd2a42de14b53011f94c4053c96a421e521013f23e90bf92d4843d13a42be495216f16480bf9434053c2ff7ddffdbdfa0000000604de175bff7ffcaff00000003026f23e90bf86cd14447e29d215f0c3d5eff7ab4f8000000189079be4453c3668a223fc551c085b03200000006223e23091c5fe37ffffba6c0000000c09bcd3a42be0ffbcd7ffeef900000003026f25a90878c2405fc5aa02fe2dd211f26e908f8ad4843c56a421e18e9dfbfdcc1b00000003226f16290a7ffbd763cee1e00000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,68),(2,38)] 0 46 52 0x109f9c64453ccd8a429e689213f344909f9ad4843cd6a421e689213f244909f9ad4843cd6a421e6dd211f33e90bf842de1ae4b0937ea3ad6caea5f00000003111f48a88a7999f485fc5ba02fe6b5210f290809f84ecf76fbb79d80000000c487c93a42be18fbf9eeffe5f00000003226f166909f99f485ffd5f78f76f6580000001888f98ad4843cc016f333c88a79ad4843ccf2229e679114fbf7bef6cfd2e00000006223e6c5214f36290a79c34453c2de76f7b7bdbc00000006243e695216f38688a794c4053ca1a229e50d114f38688a79ad4843ce1a229e69d215f17a98dbf3ffbfe5f00000003120f085ff69ceb746b6e80000001888f8b14853c58a429e6b5210f29880a78b0405bc8fa42fe6b5210f34a90b79a5485bc56a421e709114f37298a7d7bf77746e9e00000003111f16290a798b3484fcd13a42be6b5210f35a90879a34043ccd0a021e6b5210f23e90bf8ad4843c56a421e705114f38288a78dada3feba5900000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,68),(2,38)] 0 52 57 0xc44fdff9fbff000000000188a7984dd7424de6b5210f35a90879a74857cd2a42de6a9211f35a908791f485fc45baa8847d16a421e667d217f34a88a7b38ef17abed900000003111f3334a90b79aa4847c017f28680a792d4843c27265cb972c5c00000006245e108f842de691114fd757ebf55cbe00000006223e66c5214f36290a79ad4843ce5a021e47d217f23e90bf91f485fcd6a421e29d215f57298a79dbff6aede9e00000003111f33334a90b78a74857ca62029e695216f290809f91f485fc59202fe6b5210f0be97f5bfad7d00000001890f91f485fc8fa42fe2b5210f34488a7b99bf1362ed700000003111f34e90af9a5485bcd6a421e695216f344808785fc5feaff53f80000000c087c912027e6b5210f24a90b791f485fcd2a42de47d217f09fd8ffc7fc3f80000001890f8ad4843cd2a42de685114f15a9087d7bdb69c4acc00000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,68),(2,38)] 0 57 62 0x66b5210f36290a79a74857c58a429e47d217f25a90879234043c96a421e495216f17880bf8b7405fc8fa42fe47d217f16e908f8ad4843c56a421e2b5210f16290a7e83b21eae65e00000003111f334e90af9a74857cd3a42be2dd017f34e90af948404fcd3a42be15b3e9bf6deb600000003021f34e90af9a74857c56a421e69d215f085fdfd558f76d6c80000001888f8b14853cd6a421e29d215f25a90879cb4043ce52021e47d217f23e90bf87fefa2ffbf05c0000000c483c8fa42fe2b5210f0d89e8893c58a429ffcfb5a327b780000000c447cd3a229e6c5214f15a90879a5485bc8fa42fe69d114f29880a79274453c8f2429e6695216f0b6ddb7edb76d80000001890f9a74453c31f7fdfbcfcbe0000000644de2b5210ff2770f6d4db600000006223e6695216f339888a794c4453c1fe2fe57fa9fc00000006043e6b5210f244809f9cc4453ce62229e67d217f15a90878b3484fc114f15a908797bf365e9ec600000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,68),(2,38)] 0 62 67 0xd2a42de2b5210f34a90b79234043c2db176eddb97600000006045e4b5210f16e80bf925485bc56a421e47d217f34a90b7842fffa9b97abeb740000000c447cc58a429e617fb3bfff76ff00000003024f23e90bf8b7405fce4a021e8331cc4de9fdbf3fb7c0000000c093c5ba423e18fb53bdd7eca00000003126f15a9087eab7a7eeeedb00000003111f166909f9a5485bcd2a42de695216f23e90bf914a51009f8023e89d215f0843cd2a42de695216f16e908f9a5485bc56a421f7ea8df783b5c0000000c447ccd2a42de2b5210f25a908794c4053c8fa42fe489213f23c90a791f485fcc519a2884fc56a421e2d52016b5eebddea0000000604fe2b5210fae7bcf29f5b800000006223e6614ebcf9dfbe3b00000003024f24e90af9274053c394a2023f23e90bf922404fc92a42de6f12ff3d7ffd9dfc0000000604fe108791f485fcd2a42de10afaa5485bc3668a223f15a90879fbc679c1c9700000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,68),(2,38)] 0 67 77 0x16290a79314853c99a427e8b5210f16e908fbbbfd7feee0000000003111f16290a78b7405fc017f28a80a7856cfb6fdb7a000000000c087d13a42bf6effcfbb7a000000000c447c59a427e662cd213f15a9087efbdf7fe7e8000000003111f16290a78b3484fc98a429e4a1014f29880a78b14853c264c6026f166909f8b14853c59a427e18738ecef1c8000000003024fec7dadfda58000000006223e2c5214f16290a792c404fca62029e489014f26290a78ad4843c56a421f4efdddf3fb400000000c447c58a429e2cd213f44e90af92b404fccc58a429e2b5210f5b5f6ffd7db000000006223e6895216f16290a799314853c952023e4c5214f15a9087beaef1fefedc00000003111f166909f8b14853c92a42de4c5214f15a90878b14853c8fa42fe62b5210fee5f6efcfdac00000006223e23091c5fe37fffffa6c0000000c09bc93a42be1ff9ff77bfefd00000003027f25a90878c2405fc5aa02fe89d215f15a90878ad4843c56a421e18e9dfbfddc1b00000003226f16290a7ff9d763cfe1e00000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,68),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,68),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed68 : checkOwnerSeed 39 68 = true :=
  Free.cover_seed r39 (by decide) top68

set_option maxHeartbeats 0 in
abbrev top69 : Free.Cover 39 (Cert.seedSt 39 69) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,69),(2,38)] 0 0 37 0x85bc3688e223f085bc216f085bc216fffafffd5c00000006049e10b78ae4843c3688e223f0843c216f45090af842de7dd9a6b37a380000000c447c592429e10b78a84857c572421e4a1215f0043c490242fe501013f085bc5a2427e10a70d786bc1400000003021f18db5f3bcd3c00000006223ea8d010f15a80bf8ae4843d20a02fe501013f15c9087842de1dffb377fa380000000c447c54242be2b9210f085bc90242fe64a1013f004fc216f128480a78ae4843c216f55c90878ae4843c216f0663c9bbc96400000006223e10bf842de2a5013f005fc202dff9fbfd3400000006049e1087842de10bf842be62b9210f026fdfd8b55400000006223e2c9214f085bc572421e2c9214f10853c5da02de10b7842be2a1215f0c02fdf7fff5e000000018137842de10b7807e6e6d7a2400000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,69),(2,38)] 0 37 43 0x85bc216f15c90879284857c216f085bc54242be4a1215f0843c215f0d91f8893c572421ffc9f8fd3aab80000000c447c216f30babcff5f9b6b000000018127842de16d6f6f7b72da00000003021f085bc216f09e8a6f65333200000001811f8774efdfe6c9d80000000c89bc215f085bc33efe7b79ed7c0000000644de2b9210f085bc200bdddeeed7000000006243edded9de7c8500000000c447cc215f0857c215f0857c216f24e80a7842be10af98be7315f7ef7ddfafe00000003027f085bc217fee1b5bbbf57400000006223e610b78ae4843d51a021e10b7842de511014f15c90878a84857fbbaf6eafe5f00000001888f9920485fc216f15c9087891f4853c572421e610b7842de10b7842be19f5fdfeffe3e00000003226f15c9087b77f2f694a3600000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,69),(2,38)] 0 43 48 0x216f33988087920485fc216f085bc572421e10b7842dffdfdbdf53a380000000c447cc210f085bc210f25090af8421e1087842de10878421e10b79a0485fcd4242befdffada1ea280000000c447cc216f35090af9a0485fc216f085bc93a029e17d2f7fb56ef600000003024f15c90878ae4843c54242be701114f085beb86f7febe5100000001888f8b24853cc216f0b59f7ebbcf57000000018127a2e4843c942029e68d010f085bc216f085bc8fa429e50d014f07b9fdefed77700000001810fa2e4843c29a4fefff349c0000000624de2a1215f0857c54242be10b7866df7fa6edae80000000c49bc54242be10b78b24853dbbb21d4880a00000001888f8b4484fc216f085bc5c2423e10b7842de2a1215f085bc59a02fe10b7842de2b9210f15c9087842de10b78b84847c572421e10b7ce2b8df5d0b200000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,69),(2,38)] 0 48 54 0x339088a799ae4843cd72421e681217f15c9087842de10b79ae4843cd72421e69d014f356908f842de10b79842de10b79ae4843c572421e10bf98518b69e4ba00000003111f085bcd72421e10b7842de0ff6fefbdfcfe00000003024f29880a7842de2b9210f35090af842de68d213ffedc4f5bfd6800000006223e6b9210f3085bc2fefcbf37fdfc0000000624de0ff7d6fdfacfe00000003024f085bc91a427e6b9210f07faff7edfe7f000000018127835dbeeb77d9780000000c093c210f085bc216f35c9087842be10b79a84857c216fceedcf10353800000006223e10a799842de10b79284053c93a029e531014f33e88a7842de47d114f24090bf842de67d114f33e88a7d91fc2edee2e00000003111f3085bc216f085bc216f085bce22229e68d010f085bc216f28888a7920485fce22229e10b79c44453c572421f51d5ac577ad80000000c447cc216f35c90879c34453c216f35c9087842de10b792e4843c572421e6ad211f085bc216f28688a79ae4843ca1a229e10b78ae4843c202fedff6fdb400000006243e10b7e84e88f1ecb800000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,69),(2,38)] 0 54 60 0x216f36490a785fd7b3ebffbf00000000c49bcd42229e6a1114f3468087920485fc216f15c9087867d7e7ffef8f80000000c483cd42229eed7a3be7faf00000000c447cd3a229e6c9214f35c90879a74453cd3a229e10b79a0485fc93a229e10b7842de10b7842de69d114f085bcd72421e69d114f085be998f26ef25d00000001888f842de10b785fdfe9f97fbf80000000c49bcd72421e17f7fb7e5fefe00000003126f0843c216f39888a7842be608a7ff37e7ec5aae00000003111f085bcd72421e10b792b4847cd5a423e10b791f4853cd72421e10b7842be6a1215f34a88a7842de10b79a54453dfbf3536bd1200000001888f9ca4453cc216f085bc2fcabfbb57df400000006049e10b79a0485fc93a029e10b79ae4843c572421e2a1215f39488a7842df61cea777bae80000000c447cc216f35c90879ae4843cd1a021e10b79ae4843c016f15c9087842de10af9ae4843c572421e10b7af7aeee0fa3c00000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,69),(2,38)] 0 60 65 0x15c9087842de481217f45c90879842de2cd016f24090bf9444053cc572421ff54d8f57faf80000000c447c216f0bbb6e7feff60000000018937853064c99322400000000c48bc216f25090af842de823fdd79bfffbf80000000c05fc572421e10b79ca4043c268ae027f15c908798ae4843f296e36efb5b00000001888f8b4484fcc90242fe10b78ae4843ce62021e47d214f15c90879842de10b7842de10af867d7b7fbffaf80000000c89bc572421eddf8bda52ad80000000c447c216f0da23888fc216f085bc2d6fefafffd5c00000006049e10b792e4843c3688e223f0843c216f15c90879a84857c216ffeecd359bd1c00000006223e66a5114f085bc90242fe2b9210f24e80a7842de481217f09fa7dfdebf4f000000018137842de2b9210f0cfa7d6ffcf0d000000018907ec6daf9de6be00000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,69),(2,38)] 0 65 72 0x15c90879284857c992429e62b9210f085bfebff7f4ff4c00000001888f9842de4a1215f16490a7842de10b79274053c592429e2b9210f15c90878a84857c592429e10b7d60deffdfca000000003111f168909f842de10b7842de10b78a84857c216f16680bf842de10b78ae4843c572421e10b7842de1b857110f8ae4843c216f9c571bebe16400000006223e10b7842de2b9210f25090af842de10b78af405fc94242be1087842be1b23f11278ae4843ff83f1fa7d5700000001888f842de617569febf3ed600000003024f085bc2dadedef6f5b400000006043e10b7842de13d04deca6e6400000003023f0ee95fbfcdd3b000000019137842be10b7867dbcf6f3faf80000000c89bc572421e10b786e15c443eddad9de7e8500000000c447ccd4242be6b9210f35090af9a84857c216f24e80a7842de10b794247e93bfdaf77b000000018127842de10bff705adddfeba00000003111f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,69),(2,38)] 0 72 77 0x2c9214f25a809f88c05700bf9324853c27c75febafc0000000006047e10afaf7eeff9fa0000000003111f085bc216f1129880a79df1fc7fdfe8000000003111f126490a78027e10b785b9bfff77fb000000000c093d14242be2d1213fdeffcf3b7d0000000006223e10b78b24853c216f085bc216f15c908792b4047c572421e2a1215f085bc572421fc57e2ff7b2800000000c447cd262021e10b7842de610b7fb7fef7ddea000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,69),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.of h4))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)) (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.of h8)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,69),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed69 : checkOwnerSeed 39 69 = true :=
  Free.cover_seed r39 (by decide) top69

set_option maxHeartbeats 0 in
abbrev top70 : Free.Cover 39 (Cert.seedSt 39 70) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 0 35 0x1728887888ac4043c5ca62be23119c229e2cd312f117298af888947445fc430debfd7fadd000000006043e24e5315f17288879394c57c45ca62be22f5014f18698b7802de184ef6f7b7ac800000003022f117c98bf8b94c57c45ea02de0000408000000000000c80204040104000000001813f8603fdfeffbbc00000000c097c117f045fc52202de408bf8b5445fc45ca62be22dd314f0057d53a029e00a78bd4c43c4117f27298af8888c14043c445c2029e208bf860bfc7fe3fb100000000c48bc117f0040004200800000000640200001900000000000c09fc461a62de18b78603d7bf7ef9e00000000c08fc5ca62be0087889394c57c101f7efdfbd7000000006047e18a79394c57c4444a1a02be30d316f127a80a79424043c5d2029e2230d316f16a80a78203f45fa2f9000000000c08bc0000001000000000001900150420102800000003027f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 35 39 0x2e1115f105dae808bc5e2221e209ebf7ef9fa7400000003023f10d97b3f67ec3c00000001810f82f3efdefdf9d00000000c097c61222de00878882fbfbbfff71f00000000c097ca5a02be529117f119680879204057ca2a02be22f1110f0043c36c3d87b0f41800000006043e26e5012f0cf2e7d73e31e00000001891782f9fbf7efd9b00000000c08fc45ea621e30d316f005fc809050011120000000180bf8b94c57c5ba629e2e5315f17a988788ae4057c5562029e22a89010f129488af8c1445bc461a62de2525010f10cf3f7efdfb5600000001811f88ac9405bc5ca62be00b788ba4057c85ba22be2104000042000000000c800a0800801400000001813f822fe2e9110f418698b7863be7fcff9b700000000c087c5ca62be00879254043c9ea621eb01116f17a9887886fd4c043e2515015f128680af88bf4057c612021e22ed015f18880b78ba4443c0110100802200000001908483000909000000003027f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 39 42 0x8ac405bc602221e489017f16280af8bc4457c5e222be1d6baf75ee2dc00000003021f111045bca4a021e0eeff7ffbf6dc00000003022f129698bf8c04443c1fdfbd7efc9b800000006047e208b788bc4457c017fa1553e9140a80000000602fe2d5010f17288a79c5445bc5da22be0ba5b0117802de00b78c34c5bcd5a029e24fd110f27e8887945445bc5da22be24dd117f07e7ff7ffbd7c0000000181178bb4457ce2a22de22ed115f0cb77dfbefd56000000018917a204f93a6409c00000003017f16a8087802fe331117f162808788b24057c5d222be2b1010f25a80af88ae4dd3f7efd7a6200000001811f89284057c45d222be24e9115f128280978ba4457c1380b9d05c88000000006049e305014f28480af98c97108a79404057c5d222be531117f005bc3fdfebfffd1f80000000604be44408bf90189008203000000003017f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 42 44 0x5aa427e2cd214f316690a78a374f1fadff5ffdcb000000003226f16690a78b24fb36ff57e66c000000019137854ae5a77253b00000000c08fc3fd3f6bbfb8780000000644de2bd210f0bf3bf4ffef76000000018137927485bc375bb73fead700000000604de200afba4f00a785bbfddffe6bf00000000c08fc2ed7f7bfb9dd800000006043ea91010f24e80a792c4847c8a5a58053d14202fe6a5215f248809f921485fca02023e14343011f8b7405fca0a027e2d53b9f7fef131e80000000644de1ee5f72fb16dc00000003221f0af5df7ff4f3a0000000181378af4843c215f0bf7fb92fed7e00000001813f921485fc445901547b22020000000198cbc57091a7800000003126f24290bf9a94857c57a421e2f9114f17c88a780000002000000000003111f17688a787bbfdf7ffba000000000c497c4dea22be209ebf7ef9eaf400000003023f37a88af93d4457c5ba22fe008789414443c4e3a22de4f5115f24080af8888bc4053c9ea22be21befdfbf7ee5c00000003123f17688a7922344695446800000003017f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 44 48 0x221e301114f138488af89424457c1fddffac8d5f80000000604fe088792c4057c110f0443cd0a021e509115f28488af8221e481015f0443c110f0443c612021e0fefdfbf1eedc00000003023f138488af9c04453c110f28288bfc428f08c8a5000000003017f39688b7886bd6c24fe208879cb445bc62a221e222505115f28288af9214043ca5a62fe515110f128288af89c9405bc5e2029e22fd114f2005fc635814d0c6a0000000180bf8c44443c5d222fe08b78b14043ce0222be0b1410127929445fc4a5222de2311110f29698bf94a4043c9f2229e50d015f07b33ff763f6e00000001812f9bf4057c622221e2311110f38088af88be405bce0222be2aa7d22851400000000c05fc85ca225e08b79c9445bc5ea229e30d110f0443c1fddefffb5df80000000604be2e5112f27e88af9274057c44dea229e32d010f286888793f4457c45ca225e2725116f005bc61a221e2e5315f29088bfc20ec486861c00000003017f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 48 54 0x453cd22229e691114f045fca62221e2295010f34888a79a44453c44e02029e331110f134888a789a44453ca1222fe4b3b4e95163600000000c05fce3a22be715114f04f5fbf5cfd7a00000001811f94b4443cce2a38453c44a5a221e0c45501179a04057c44a5a221e20bcff9fb3fe7c00000003021f25d75632eb8e80000000602fe208af9c44453ca52221e681115f29698bf89a04457cd0222be501112f129280878934445fce02225e681115f18288bfc67e46438efc00000003017f0c1712e25c42000000001890f989767ffeeffec000000003115f19288879c54457c417dffcfdff9f80000000604be515115f15088bf89454457ca4a221e709010f07f07f837c17e0000000181178c94443ce2a22be6fd112fc97fa41f90f80000000602fe709114f38888af88a1445fca42221e711115f0043ca42221e711115f128888af877af5ebd3ab500000000c48fce0202be711115f16488bf9c44457c5e2021e4d2e96dc9a1d00000000c05fc56202de705114f38688af822be705114f0453ce1a22be70d115f38688af89474443ce3a221e0eedf9772fcd800000003023f182808789bb4447ce1a22be705114f38288a78974806bfaea0000000003017f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 54 61 0x858a021e6ad114f135688a78021e4a9117f24a888789c34057c52a221e695110f135288afa3a7c39f274f800000003017f118488bf9a84457cd4222be6cd012f124e80af83fbf76fdfbb700000000c08fc44922221e6a1115f07e7deb77ef5e00000001811f9aa4453cd4222be6a1115f115488a7fe09c90ffe1000000003017f005fcd3a22bea8d110f34688878a54043c1fdfb57efddb800000006047e228d110f1139880b79a74457c44115f0443e677d58ccc6e0000000180bf91ac444bc413d7eedf3f5e800000006047e731115f34488878021e2531115f0e5288493c44e6222be731115f1358889782eb9f9d7ef9f00000000c08fc115f745c4ce2ecb80000000602fe422e5117f228688bf9a14443cd9202be685110f342888783dbfbebff7b700000000c097ca4a021e485117f139280b79c5404bd50a221e00b789214443cd0a221e0887806bfaeb00d400000003017f39488af822fe40febfedf7fcfc00000003025f1139088a794b4c5fc44e1a02be721114f07f76fcdbf76e00000001811f8aa04443c5e2021e80887d2b5ec73a46800000003017f005fce4a22be68d115f07f1f7f73ef7e00000001812f83eaeff9ddfbb00000000c097cd4a225e0feef7efdeefc00000003025f041780f407e020000000181178021e22709015f3868087883fbf6ebdebb700000000c08fc45e2021e30d316f0477efd7bf76e00000001811fc60e5e7d8c1c00000003017f = true := by decide +kernel
  have h8 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 61 65 0xd9a225e72d317f166889783f86fe3ff1bf00000000c08bc59a225e0b44f011788021e4a1015f24e80af888a3445bce5a021e6b5115f0057c4010f16688978bc4043c116f18698b788bd405bd550a25f2a200000000180bf911ae4453cd72229e0c89dfffffe4000000003027f15088878b04057cd1222de13edcfeeff67c00000003122f105921809fc4a6202be4b9114f29080a7837af57bf7e9d00000000c08fc96222be200af8c14043c44d6222be2a1110f15c88a78ae4453c88460877900c0000000180bf9ab4457c56a229e6ad115f1214e888789ab4457c53a221e00878aa14043cd6a229e481015f134288b79ab4457c45ca025e08af92b4457cd0a22de229d110f14e88878ad4453c017f051473a408280000000602fe2e5015f1235488af8221e6b1114f118698b79aa4457c110f10443cca523804bc550222de2725016f34088b7822be08878221e18eef7f7bfa9c00000003122f415888a78221e088782417fb8048000000003017f = true := by decide +kernel
  have h9 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 65 69 0x15d6bfd7fac0000000006043e00bf8b74053c58202be2c5115f15a8887822fe2c5115f1124e80af94b4c5fc98a22be50d015f39880b789a7445bc458a22be42b5110f15a88878ad4443c53a22de6a092fa4d0100000000c05fc45ba029e2c1115f1045bc116f045bc116f16088af83bb77feffdbf00000000c087c90202be515015f10de2f7efdfb7600000001811f8ac4445fc1ddbbff7fedf800000006043e2208b7867b7bdbdedaf00000000c08bc116fe034df03c0680000000602fe26d544225e2c5114f156888792f4457c44d2a22de4bd115f29698bf92f4457c8a2a38053ca02025e20be6efdfbf6ac00000003023f29698bf8021e301117f15688878af4457c017fcdd4492599a80000000602fe22a9110f511f1effbf7fdf000000006229e00b78b04453c497222be21ae25c4b8961000000003121f29080a791176f7fefefedc00000003115f294808792e4457c552221e08af9bf4057c110f06f5bbf7efd7a00000001811f8b4444bc116f4217a9887d4c58ccca88800000003017f = true := by decide +kernel
  have h10 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 69 72 0x216088878b04443c65a62fe2c9015f16280af88b04443c179e3ff1ff8f000000006045e21fcf8f3e7ce9800000003123f11125a809794b4c5fc44a4a021e20ecff7ffbfed800000003022f104c126c9364180000000181179c9405bc5e2029e0fcfdebf7ecd800000003023f17880af88ba4057c45ca62be2c1110f005fe004072040080000000180bf98b5484fc59a429e69d216f16690a79ae4ba3fffe4757c00000001813785b88df46fa3700000000c087c2fcbfff9ffd780000000604de2a5215f0ff3afdfbf76e00000001911786d524447e2bd210f08f1f3e7cf9720000000181178ac45717e3f7fff9ef800000003027f256809f914c55009f9274053ca62029e485217f290809f921485fc922027e48d013f24090a78029e511014f28680a79294857c90a42fe142070e1c387000000003022f15e908788c86f15877acfbd67c00000003023f0bb3fe7ef777e0000000181378af4843c57a421e8a5215f3196da31ce8edfffcf00000000604fe2d5213f1789863fbe9fec5c00000003226f15e9087842fe485217f10 = true := by decide +kernel
  have h11 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 72 74 0x16690a78a94857d14a42be2bd210f55290af8af4843c93a42de89d216f45290af92b4053c010f15e9087aa44043d54a42be4cd214f17080b7924484fc99a429e501011f28680a78421e8a5215f44e90b787dafefa7f31800000000c89bc57a421e1f6fdfbf7e6c000000003222f0f37fefff6e700000000191378a84437fb777bd3000000001813f8a7485bd030048c222000000001888f8b5484fc59a429e2cd214f16690a785a87d63eb1b400000000c087c36a92223f0a867573ab95000000001810f8b34853c3f5bbcbefe9600000000644de49d216f0043c94a029e4a1014f26690a79334853c5e202fe2bd210f248809f8029e50d013f28880a78c54fd3fff79ff780000000181378b8405fc27573bffefce00000000604deabd210f0857c57a421e2ed3613f8bafd4600000000604de2cd214f15e908790140242324000000003111f = true := by decide +kernel
  have h12 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,70),(2,38)] 0 74 77 0xb34853d13a42de2cd214f16a909f84fb77fbbfd8000000000c087c58a027e2d5213f25c809f92c404fc95a027e1bf65013792c4847c93a42de529014f29280a7927485bc5aa427e13efffde6fe0000000003026f182809f8421e89d216f16a909f8b5484fc5aa427e2bd210f0857c57a421e2cd214f681220c0000000000006223e2bd210f16a909fa27485bc59a429e2cd214f15e90878b5484fc962027e4ad013f1186da017f26690a792c4047c92a029e2525014f2988087927485bc214f08f7e7ff3ff0000000001810f942404fc60a027e2d5213f16690a78b5484fc3bdfbf7ef5d0000000006445e2bd210f16690a78b34853c2bde6bfbff9000000000604de3153386476b270000000000644de0ab8000040000000000c447c57a421e2cd214f45290af8af4843c54a42be2bd210f44e90b792f404fc962029e00bf9334853c95a027e2f1017f126690a7948404fca42029e515013f15290af9434053c210f15290afa27485bc5ca53a96de2679000000000c09bc57a421e1042a54a9528000000003022f0a239760ec4600000000189378bb4d25defcff520000000018137a0600918444000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,70),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h7) (Cheap.HC.app (Cheap.HC.of h8) (Cheap.HC.of h9))) (Cheap.HC.app (Cheap.HC.of h10) (Cheap.HC.app (Cheap.HC.of h11) (Cheap.HC.of h12))))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,70),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed70 : checkOwnerSeed 39 70 = true :=
  Free.cover_seed r39 (by decide) top70

set_option maxHeartbeats 0 in
abbrev top71 : Free.Cover 39 (Cert.seedSt 39 71) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,71),(2,38)] 0 0 40 0x582421e4a5014f16090878b04843c91242fe2c1210f24490bfa2a4857c91242fe2c1210f1609087fddf8676fc9800000003111f24490bf8a8485bd15242be2c1210f254809f9274053ca2a029e309013f180809f8b04843c217f1609087bc9f8fe5be6000000003111f45490af8021e4ad013f24a80a7802fe2c1210f55090b7842de77bcefdf8ae00000000c447c5a2429e23098c627bffbdff9400000000c88fc582421e2c1210f086feffb5df6c00000001813f8b04843c010f25280a788b04843c582421e2cd31bb7ffbf75200000000644de2c1210f0857c55242beaa1216f03707f8f15a000000006223e10bf842fe4a5014f54e809f842fe2c1210f1609087842fe16beefdfb3200000000c447c5f202fe4a1014f0053c013f17880b78bb405fc94242de2f1017f56890a78b44853c5a2429e2d1214f15490af81ff94f2e83000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,71),(2,38)] 0 40 46 0x582421e1fceffffe78d800000003226f0db25888fc010f30847c582421e485214f280808f98b04843c582421e10bfecbf2b9736e800000003111f35090b78b04843c582421e6489217f24280a798b04843cd4242dff57aeedef2e00000000c447c582421e2f5016f25490af948404fd54202de485214f17680bf9434053c54242de489217f1609087922485fd55242bff77ee2c370e00000000c447d54242de10af8b04843c215f1609087842be10af842be515014f0857c33bff7ffb55700000000644de10bffcd8afc7eea800000003111f16090878b04843cd4242de2c1210f160908792b404fc90a021e511014f1609087fc35bbf7f6b800000003111f16090878b04843c36c96223f085bc582421e00878b04843ca02023e10b78b04843c51b25884fc582421e10af842de10b7e8ee3fc5a2e800000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,71),(2,38)] 0 46 52 0xce32229e689217f160908792b404fca32229e519114f28c88a79444053ca0a027e719114f38c88a7a2a4857c582421e719114fdaeb1ea07cf000000006223e2c1210f36890a78b04843ce2a229e715114f2111ebf9ffdff1f000000006221e715114f28a88a79c04047ca2a229e6a1216f38a88a7842fee27afe1f5ba00000000c447cce22229e711114f25280a79284053c91242fe10879c44453c582421e13dfb3ff77cf000000003126f16090879c44453ee77cf79764c00000001888f8421e6a9215f37c80bf802de10878bb405fc210f0b6bdbdeded6c00000001890f9c34453c210f0843defddb79f44c00000001888f998b04843c582421e15de7bffdbec800000003026f24490bf9c2404fc91242fe10b7cdbbbfd5baf800000003111f16890a798b04843c582421e2c1210f55490af92c404fc95a027e2c1210f16090879aa4857c91242fe531010f35490af9444053ca0a027e489217f08083060c08300000000189178404183060c1800000000c48bcd4242de6a9215f35490afb563306254b000000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,71),(2,38)] 0 52 59 0x19be405bc942029e531014f290809f9bc405bc5da02fe49d114f35a908f86d10c449e49d114f0453c582421e689217fbbff09e5d07000000006223e6d1214f34490bf9cc4453ca62229e8a9215f24e80a79cc4453c582421e6a9215fbb7d0feefdb000000006223e66a1216f256809f9aa4857c582421e511014f35090b78562d5ab56a9400000000c48bce5a229e2c1210f1609087bdff32f7ea2800000003111f39088a789c84453ca0222fe2721114f0d0d23a47486800000001890f8229ff7e7f25bfbc00000000c05fcda2429e2c1210f35090b79a94053c5ba02fe6b5211f35090b79b5405fc90a029e711014f35090b79a8485bdeebc25b5f7c00000001888f9852114249e489217f17c80bf9a8485bcd9a02de521013f24a909f9214853c5da02fe2c1210f35090b79a8485bc268ba126f34488a7f5eda837fc2000000003111f0453c114f16090879a14853c1eb7f7b7bddd000000006043e485214f184809f9a14453c216f34288a7d8febf97bad800000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,71),(2,38)] 0 59 65 0x16090879294053c582421e2c1210f24490bf8b04843c91242fe6a9215f24490bf8b04843c582421ff76e19dbfa600000000c447c582421e6a9215f37c80bf802de2c1210f24290a79aa4857c5c202de10878b04843c582421e489217f082d87ec3f61400000001890f9aa4857def6de51767000000001888f922485fcd4242de2a9215f16090879aa4857c93a029e515014f184809f9aa4857c582421e10bf8b04843fe4f47f2df7000000001888f99aa4453c95a027e6b5011f45490af92a4453c952229e511014f24490bf9aa4453cd52229e10bfbdf72756de6800000003111f35288a78b04843cd4a229e2c1210f35288a79a94453c582421e00879c04047c94a229e4a5114f16097dffbbfbbe7000000003120f35288a7842be689217f1609087aa8485bf0dc1fe3c56800000001888f999a84453cd1242fe4a5014f35090b79284453cd42229e2c1210f35088a7d5af9bf7ecd800000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,71),(2,38)] 0 65 72 0x582421e1b64b111f8021e64b5211f16090879214853ca02023e62c1210f1609087842ffb2fcae5edba00000000c447c582421e2c1210f324490bf9214053cc582421eaa1216ffabd776ff97000000006223e2c1210f17a80b792a4857ca42027eaa1016f24290a78bb405fca1a029e6a1216f24490bf8b04843c91242fe19dbfdeffee3800000003223ffb3f7161f87000000006223eaa1216f160908792a4857c582421e2c1210f24e80a78b04843ca2a029e309013f0ceefdffedd5c000000019137842fff362bf1ffaa00000000c447d54242de2c1210f16090878b04843c582421e489217f256809f8b04843ce62021e009f8b04843fc135bbaff7c00000001888f8b04843c582421e1b64b111f8b04843c582421e00878b04843ca02023e725010f160908785365cf9f3e3c00000000c08bc582421e10af928485bc216f35090b7e8e63fc5a2e800000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,71),(2,38)] 0 72 77 0x972029e4b9013f256809f898c1404fc5a2429e2e9211f1609087bdf5aff13e0000000003111f16090878b44853c582421e15d9effddfe0000000003026f16090879344853c55a027e501011f0acff6ffb7f4000000001810f989ebfd7fe8000000003111f16890a79294053c582421e10878b04843c582421e12d9bfbfcfc4000000003027fdbdf7fe5d98000000006223e2c1210f45490af8be405fca62029e4d1214f17680bf8421e2c1210f0a0c3870e1c300000000181178a8485bdafddb79f47000000001888f998b04843c582421e159e7bfffbec000000003026f26890a78c2404fc5a2429e10b7c9bbbfd7baf000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,71),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,71),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed71 : checkOwnerSeed 39 71 = true :=
  Free.cover_seed r39 (by decide) top71

set_option maxHeartbeats 0 in
abbrev top72 : Free.Cover 39 (Cert.seedSt 39 72) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,72),(2,38)] 0 0 42 0x10b78b14843c5ba427e2d9017f15690af8b14843c58a421e2c5210ff7f6efdfc1c000000006223e66a5216f16e909f8b14843c58a421e2c5210f16e909f92c404fc017f17480bf9c94043c5ba427e2c5210f381daddd771e000000006223e2d5214f16a90a78a9485bc58a421e2dd213f162908785eb7cfdbe72c00000000c08fd51a021e2d9017f16e909f8b14843c5ba427e48d217fa4f2d5dcf9e000000006223e62dd213f25a809f8021e4ad215f24690bf943404fc55a42be2c5210f56fcf5dff86000000006223e2dd213f25a809f92c404fc91a42fe529014f116290878b6405fc58a421e2fd013f0857c5ba427e2c5210f15290b7862ffeeb7e52c00000000c89bc58a421e6f79e53302800000000c447c5aa429e2dd213f1629087842fe2dd213f085fc962027e10bf88b14843c217f16e909f825c7eaff4d000000003111f16a90a78b7484fc5aa429e183ff7effeec000000003024f16290879354853ca2a029e2dd213f1629087807f76effc6000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,72),(2,38)] 0 42 47 0xbb4847c952029e109f9224053c5b202fe509013f28e80878b7484fc5ba427e2dd213f16290878b14843ce0a229fefddf58263400000000c447c5ba427e2c5210f16e909f8be4fd7f7fbfba780000000191378b14843c5ba427e2c5210f258809f8b7484fd25a021e6511014f16e909f8b14843c58a421e301114f18088a7d0cd77a66cc000000003111f335290b78b7484fc91a42fe2dd213f16e909f929485bc276ffefdf7de000000006049e0087941404fc2b7dff7fb7ce000000006049e2ed211f16290878b14843ece7bb701e7800000001888f8b7484fc58a421e0087842be00bf9842be10af878f1ff7fb32000000000c49bc215f16a90a7fbbb7e6dccc000000003111f0d9af809bc287adff8f1d600000000624de2dd213f0053c013f49880878b7484fc5ba427e50d013f0843c5ba427e2dd213f316e909ffb757d078cd000000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,72),(2,38)] 0 47 54 0x5ba427e6a5216f0043c017f28680a79224453cd12429e689214ff5fcfed7a9e000000006223e71d114f38e88a79c74453c010f35280a7943404fc5ba427e8ad215f16290879c74453fdba9fd75e5800000001888f9c64453c962027e6b9011f16e909f9464453cdd202de6ad215f38c88a79c64453c5ba427e2c5210ff7ee9b9b39a000000006223e2c5210f16e909f8b7484fc5ba427e2c5210f0453c58a421e515114f24e80a79454453c5d202fe515114f16e909f842de17bff9eedfcf000000003126f02ded55ee9e000000006223e6d5214f0843c210f0843ce22229e511114f0843ca22229e711114fe2dadfcff9e000000006223e650d114f35a809f8021e009f8b7484fca2a029e50d114f28688a79a9485bc55a42beefb9f5a733c00000000c447c5ba427e2c5210f16e909f8b7484fc5ba427e2c5210f16290879ab4857c5ba427e0087923485fca62029e731010f35690af8b14843ca1a027e505013f35690af8b7484fc215f16e8f27dedfdecf000000003026f16e909fc15167085ce000000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,72),(2,38)] 0 54 61 0x62c5210f16290879294453c58a421e4a5114f162908792b4053c962027e2e9017f39680878b14843c58a421e2dd213f84b87d5fe9e000000006223e66a1114f16e909f9ae4847c1b7f6bf7f7de00000000604de4a1114f24690bf9ae4847c5ba427e2c5210fd0feaddff8e000000006223e69d114f0043c5ba427e515014f282809f9a9485bcd3a229e69d114f34e88a798b7484ffdfda7f44e5800000001888f9b54853ccd8a421e731114f39888a78b7484fc5ba427e00879cc4453c210f39888a79cc4453cd8a421e08a7aa6577e7f83000000003111f16290879ad404fcdf202de705017f24480a7923485fc5b202fe6ad215f35290b785e5ffaffd73c00000000c487cd2a229fefd9e537e3800000000c447c962223e08a78429e208a79a44457c114f000201000000000000063ef9bf0effb000000000c09fccd4a42de28d217f16290879a9485bcd5a42be2c5210f16290878b14843ca0a027e2ed211f16290878af4bdbbff3efe70000000018937d2c97eea7cf000000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,72),(2,38)] 0 61 67 0x2c5210f16290878b7484fc5b202fe6ad215f16290878b14843c58a421e2c5210ff7d6efdfc1c000000006223e66a5216f16e909f8b14843c58a421e2c5210f16e909f92c404fc93a029e2e9017f39280878b7484fc58a421e70395bbaef3c00000000c447cd6a229e2d5214f15290b78b14843c58a421e6a51c4a0f59941e000000006041e68d010f16c80bf8b7484fc58a421e2dd213f24690bf8b84fdf8fdfbf078000000018907d2796aee7cf000000003111f1629087992b404fc5ba427e515014f282809f8b7484fcd5a42be2c5210f16290878b14843fdfc9fb55c7000000001888f98b7484fcd5a229e6ad114f16290878021e4ad013f25688a7923485fc95a229e2dd213f35688a79ab4453e5570f77de5800000001888f99aa4453c96a027e4a9114f16290879224053c58a421e2d9017f35488a79aa4453c215f16e909f9aa4453cd5a42be6a9114f35488a7bbde794cc0e000000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,72),(2,38)] 0 67 74 0x62dd213f16a90a78021e009f8b7484fca2a029e2dd213f16e909f8b54853c55a42becfb9f5b733800000000c447c54a42de4a9014f084fc912029e2d9017f284809f8021e2dd213f16e909f8b7484fc58a421e2c5210f1629087f9f77d6198d000000003111f16e909f8b14843c5ba427e2c5210f16e909f8b14843c962027e2dd213f496808799444053c5ba427e2c5210f16290878b14843d54a42de2d5214fa19aef4cd98000000006223e66a5216f16e909f923485fc5ba427e2dd213f16280b78531cc049e0087941404fc2b6dff7fbfce000000006049e2ed211f16290878b14843eca7bb703e7800000001888f8b14843c010f16e909f8b7484fcc5ba427e6ad215f1529f99ffffdf0b000000003226f45690af8b14843fdddbf36f66000000001888f923485fc276c2026f0043c58a421e2dd213f07dedffe5ff780000000181378027e2dd213f16e909f842de6a5216f16e909ffbd56f8f34e000000003111f = true := by decide +kernel
  have h7 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,72),(2,38)] 0 74 77 0x12c404fc5ba427e109f9354853c5d202de2a5216f45690af8b7484fddffb6e6de0000000001888f8b14843c5ba427e2c5210f162908792c404fc92a029e2c5210f1629087842de14affbbcf9c8000000003026f12fef5dfe90000000006223e2d5214f16290878b7484fc2d7bedfffbd000000000604de212b7ff7effec000000003024f0b463f7fbfc40000000018137e36f6feffcc000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,72),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)) (Cheap.HC.app (Cheap.HC.of h6) (Cheap.HC.of h7)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,72),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed72 : checkOwnerSeed 39 72 = true :=
  Free.cover_seed r39 (by decide) top72

set_option maxHeartbeats 0 in
abbrev top73 : Free.Cover 39 (Cert.seedSt 39 73) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,73),(2,38)] 0 0 43 0x2c9210f085bc93a021e0087842de10b78927404fc592421e519014f085bc216f3eebc25b5d5c000000006223e62c9210f16490878ad404fc92242fe511013f24890bf842de1601f40fa02c000000003121f6dddfebdc5c000000006223e2d9214f4649087854d7cadaf81800000000c093c592421e2c9210f25c809f8b24843ca12023e51d014f288809f9444053c592421e10af9aa485bc216f15890afa3b8ff168aa000000003111f16080bf8021e4a1014f29880a78bf405fc2e7e7bf3df9c000000006043e515014f28680a7888f7f7fbfbbce000000003213f170909f8b8484fc56242bfdff94f2e83800000000c447c55242de2c9210f164908798bd405fc91a429e62c9210f1649087b57aeedff26000000003111f085fd55242deab1215f085fc96242be4ad013f1005fc57202fe505014f15890af842fe49f8fe5bea000000000c447c52242fe2c9210f16c90a7861fefef3fbb000000000c89bc4483fd7fffaf600000000180a78b24843c952027e2511013f16c90a78be404fc216f55490b782ea5f5e6ac000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,73),(2,38)] 0 43 50 0x192c4857ca22229e6c1017f256809f9444453ca62029e00b79444453cd92421e511114f078fdfffbf9700000000181378c44453ca22229e691217faf6d45afe10000000006223e705114f0443ce0a229e2b9010f0057ce1a22be50d115f128688af889c34457c60222fe2705114f38288a78b94c57ce1a22bed13dc70de2000000000c05fc592421e6b5013f0043c211f25080a7927404fca42027e519014f178908f9aa485bce12229fddf86767e9800000000c447c92242fe6a9216f15a809f802fe4ad013f005fc592421e491217f35890aff6fa3fdcfa6000000003111f16c90a78b24843c3edff5ffed9c00000000644de2c9210f0b9ddf7bbbe7000000001812792a485bc91a029e531010f288809f8b24843cc217fc4f5fcbeb54000000006223e2c9210f0857c215f0857c5fa02fe2c5017f25490b7842be10af9434053c215f5649087924485ffbbf7161d87000000001888f9aa485bc972027e00a7aa44043c592421e521013f280808f8b24843d16242be1231558aac04000000003121f170909ff7bcd9df48e000000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,73),(2,38)] 0 50 57 0xdb2429e2c9210f34890bf9ad404fcd5242de0f5bfdbdffa6000000003026f35490b7842de1777bfbdfdae000000003121f49688a7e3fafb5eea6000000003111f39088a783db7b676de9800000000c087c1e7fefbdff9c000000006043e2709015f59088a79c84453c00040000000000000018f6fe7de5ece000000003027f34690a79b0405fca62029e2fd017f35890af9b24843c210f38680a79a34853cd2242fe2d11ebfff57ff5c00000000604de68d214f35490b7f7bef28bb28000000003111f25880a792b4053ca42229e49d014f16490879c04047cd5242de156ff6f7fa6a000000003123f316490878b24843fbfe65afd45000000001888f9c74453ce3a229e4ad014f0043c93a027e519014f0843cd92421e71d114f38e88a7855f7d6eefa9800000000c093cd92421fcef9ee2ec9800000000c447cd5242de6b1215f28c88a79464453c592421e6b5013f28c88a78b24843ca32229e519114f085ff9b15f8ffd5000000001888f9c54453c210f082fe77f3bf0000000001890f8421e10879c54453c210f25c809f9454453c210f0843ca2a229e115fcefe67e2000000003121f0843c210f38a88a79c54453c210f35490b786e0ff0e2a4000000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,73),(2,38)] 0 57 64 0x316c90a79ac4453c592421e6b1114f25680a794c4053ca42027e701011f35888a79ac4453c17e7aebfd7000000001888f9aa485bc592421e2c9210f346808792b4453cc592421e2c9210feaf5ddbfe5c000000006223e691217f35488a79ac4857cd52229e4ad013f39680879464053cdfa02de2c9210f35488a7842fe6a9216fe4fc7f2df50000000006223e6d9214f15e908f9b24843cd4a229e6a5114f0bb6d5ffefe500000000189379294453c592421e4a5114f29880879294453cd4a229e6a5114f085bcd4a229e6a5114f45d43ebcd58000000006223e6a1114f16080bf9284453c3efffbb9ffd4000000006241e10879a84453c2effeb6fdddc00000000604de13070c1c3860000000003022f04a1c2870e1400000000181179a84453fbf76de7d13000000001888f9a74453cd3a229e691217f36490878b24843cd3a229e69d114f25680a79a44043ca62029e521013f380808f9a74453cd6242be69d114f0da58bbdf58000000006223e6731114f39888a78b24843cd1a021e719014f16490879cc4453c56242be08a7d6bee7dfb26000000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,73),(2,38)] 0 64 70 0x2c1017f15890af94c4053c95a023e2c5017f25490b78029e491217f28680a78b24843d592421e491217feefdc587e1c000000006223e4b9013f25680a792a485bca02023e2c9210f35490b7842de2cd3ad7febbb50c00000000624dfdef3bf7e2b800000000c447c592421e49d010f0043c94a029e4a1014f124e809f8b24843ca32029e4a9216f16490879f75e12dafae000000003111f316490878ad404fc92242fe511013f24890bf842de167637b1bd8c000000003021f6dddfebdd5c000000006223e2d9214f464908785c7dcfcfb9b800000000c493c592421e2c9210f25c809f8b24843ce62021e51d014f288809f9444053c592421e10af9aa485bc216f16490878ac4857d1d87f8b455000000001888f8b0405fc010f25080a7802de2fd017f0b9f9efcf7e7000000001810f9454053ca1a029e177f86fff8ce000000003024f0dc27888fc55242de6c9210f1649087f7fa53cba0e000000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,73),(2,38)] 0 70 77 0x5b2429e2d9214f25890af9334047c56a027e4ad013f29680879464053c26bbe99fff4000000000604decdcafe7fe8000000000c447c55242de2c9210f14709e213f16490878b24843ca62021e511013f0ebff7ffb77400000000191378b24843c592421e1fcbfd7be8000000000c447cc56242be491217f264908792b404fc9b2429e531014f26c90a78429eac9210f16c90a78c0470fdfffff9600000000181378b64853c30ffff79fdd000000000644df1eda8b7fc2000000000c447c592421e2b5013f0043c94a029e4a1014f24e809f8027e519014f24890bf8aa485bc55242dfcdf8676fe9800000000c447c92242fe2a9216f15a809f8c1405bc95a027e701016f16490879ac4857cd6242bfd3e8ff77e9800000000c447c5b2429e2c9210f16490878a384f109f92a485bc91a029e531010f288809f9aa485bc592421e610bfe27afe5f5aa000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,73),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,73),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed73 : checkOwnerSeed 39 73 = true :=
  Free.cover_seed r39 (by decide) top73

set_option maxHeartbeats 0 in
abbrev top74 : Free.Cover 39 (Cert.seedSt 39 74) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,74),(2,38)] 0 0 43 0x188b34843cc92a42fe10af8b34843c59a421fbff7bcbd9a000000000c447c202448912240000000006245e1efdfbf7ef4c000000003222f44a80bf92e404fc95a027e4a1213f34880a79484053ca5a021e1087941404fc56a42be10af8ab485bf6eada8d396000000001888f99ab485bc59a421e495217f25880a78b9484fc59a421e491214f28a809f8b34843c5ca427e2cd210f15a90af85b95fcafe43000000000c087d75af4da716000000001888f8b74853c59a421e2b5215f0b7defffbde600000000181279284053c5ca02de525014f28e80a78ab485bd2feed5ffa6000000001888f842fe1b951111f802fe10bf8b5405fc56a42be1087842fe2ad216f085fd76efe4fba2000000001888f8b74853c5ba429e2cd210f15c809f9374853c4014f110857c56a42be30531bca3fdba5000000000644de2dd214f15a90af875dcd3f340000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,74),(2,38)] 0 43 49 0x59a421e6f5211f37a908f88b951109f8b34843ca1a229e2cd210f35080878423e50d114f28688a78b34843cd5a42de0e3fdfffbe6c000000003026f085fc658bd5cfb2000000001888f8b34843c5b202de2cd210f16a80bf851ffffdd6bb000000000c09bca3a029e108785a7befcf7db000000000c093c5ca427eaad216fdfb9fc3be50000000006223e495217f166908792f404fc013f25690b79a44053cd6a42be521014f296808788bd61108f842be6b5215f35a90af9c1475fadfbf5b600000000181278b34843cd5a42dfbd6770f10a000000000c447c215f0857c215f0857c215f25880a78027e10af945404fc59a421e16ff6affe54c000000003024f5369f77ced8000000006223e2cd210f35690b78b34843c59a421e00878b34843c59a421e616a777bfeb4c000000003026f15a90afaeed7abfb64000000003111f3085bc59a421e895217f1669087842de4b1014f16690878b34843c210f085bc244c993260c8000000006045e10b7a1b4ff9ec6c000000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,74),(2,38)] 0 49 56 0xd22229e691114f35a80a79a44453cd22229e691114f0043cd5a42de691114f34888a7e3f8fd9fb4c000000003111f315a90af9a5485fc59a421e00879ab485bca62029e721017f49880879c74053ce2a029e711014f37a908f842be2b5215f066ffcd5ff9200000000181278b9484fd7b6b211b16000000001888f9c84453ce42229e6ad216f0b67f9ebffd600000000189379c84453c59a421e2cd210f29088a79b04847ca42229e2cd210f39088a78b34843c59a421e10bf8af07b3db64000000003111f35680b789244053c210f37a808f99c74453f7fef6cdfa6000000001888f8596efb77dbb000000000c487c25bf3df9efc8000000006243e6ad216f25c809f92b404fc210f34a80bf8421e72d010f0843c5ca427e10bf8421f9776747fc8000000000c447ce2a229e715114f35690b79c54453cd5a42de4b1014f005bca2a027e008785bffebf35fb000000000c49bce2a229e2cd210f38a88a7842ff82f7de3cd1000000000c447c5ba429e511114f28888a792d4053cca22c8053ca22229e2cd210f39880879474053ca2a029e511114f28888a7842be511114f15a90af87abbfffd75b000000000c483c622229e311114f0c3ff5ffaf740000000018937cfc9fc22120000000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,74),(2,38)] 0 56 64 0x15690b79ad4857cd62229e6b5215f16690878b34843c962229e4b1114f25888a79ac4453c216f341f8f77dad8000000006223e6ad114f0dca8888fc5d202de491014f16a80bf92d4857c210f0857cd5a42de6ad114fddb9f93ee98000000006223e6a9114f16690878b34843c972027e6a9114f134880a79484053ce5a021e10af9aa4453c5ba5bfbdf7ff5b000000000c483cd2a42fe6a9114fceba9a7e688000000006223e6895217f25a80a792c4053c95a029e00879294453c5ca02de4a5114f35288a7842de08a79a94453d77c15deea6000000001888f858def6f7b7b000000000c487cd42229e6a1114f11139f7ebf7ffd0000000006221e6a1114f35088a78b34843c94a029e525014f398808799a84453cd42229e2cd210f35088a79a84453f18acf1edb0000000001888f8b7445fc1417380b9d00000000006049e4ad117f0043ca3222fe69d115f34e88af8b7445fce5a229f8dfcbfdf1b000000000c05fc59a421e731114f36a80b789244053cd5a42de515013f0857c56a42be08a7efcde53f768000000003111f36680a782d13c045e695217f077ffdcfffb4000000001812f9244043c4e2a225e10bfefb59bbfde4000000003017f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,74),(2,38)] 0 64 70 0x18b34843c59a421e6495217f0043ca62029e2d9016f004fc014f16690878b34843c59a421e2e5213f5cd8eb57c58000000006223e62cd210f1669087a25485fd15a42de4b1014f16690878b34843c210f1669087842de1b951111f8ab485bd0da7fcf636000000001888f988b34843cc92a42fe10af8b34843c59a421fbf77bcbdda000000000c447c299d5eeaf750000000006243e1efcfbf7efcc000000003222f0a7f3fdff7f2000000001812792e404fc95a027e4a1213f34880a79484053ca5a021e1087941404fc56a42be10af8b34843c55a42dfb716d469cb000000000c447ccd5a42de2cd210f25880a792d4857c59a421e491214f28a809f8b34843cd5a42de2cd210f25a90af8527db3ed9d2000000000c487d75af4da736000000001888f8b74853cd2a42fe6b5114f35a88a79ad4857cd6a229e2cd210f25a88a79474053ca2a029e6b5114f0b7fcffbf5b6000000001893fcb21ff2df6c000000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,74),(2,38)] 0 70 77 0x40003001800000000000c487c5ba429e2dd214f3256809f92a404fca5a021e2cd210f4bbb3f7fec0000000006223e2ad216f16e90a78b74853c59a421e2dd214f25880a7928404fca2a027e00878b74853c59a421e2cd210f15a90af842ff02f7de7cd0000000000c447c5ba429e2ad216f15690b786e544447e2cd210f24a90bf8b34843c5aa02de4c1211f16690878b34843c59a421e4ad216f0b1fefffff360000000018137842fe12c5eaf7d9000000000c447c59a421e2d9016f16690878b5405fc287fffeef5d800000000604de51d014f0843c2d3df7e7bed8000000006049e2e5213f35690b7ebdcfe1ff28000000003111f24a90bf8b34843c97a027e4b9013f25690b79a44053c58a5b7fffbcfbb000000000c09fca42029e52d010f117ac2211f0857c92a42fe6ad216f0b0fff7f9f3600000000181378b34843cd5a42dfb56770f50a000000000c447c5ba429e2cd210f15690b78b34843cd5a42de4b1014f25680a792d4857ca2a027e2cd210f0b77b57ff6a60000000018127a8b4fbbef6c000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,74),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,74),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed74 : checkOwnerSeed 39 74 = true :=
  Free.cover_seed r39 (by decide) top74

set_option maxHeartbeats 0 in
abbrev top75 : Free.Cover 39 (Cert.seedSt 39 75) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,75),(2,38)] 0 0 45 0x42de15cb7ff96be8000000003024f085bc97a027e10bf857ffcfffe9a000000000c093c45a2421e919013f0843c216f16890878ae4857c216fbb34d66f450000000006223e6b1216f085fc57242be10bf8ae4857c982027e4cd011f0043ca42027e519013f085fc217f085fc217f08884c426210000000001890f9b44843c571bebe064000000001888f9ac485bcd6242de00bf92f404fc972027e10bf842fe519013f085fc217f085fc57242bf1fc2fdee2a000000000c447c217f16890878021e2521014f0843c217f085fc215f31689087cdfbfb16e28000000003111f085fc217f468908798b8405fc95a029e10bf898b44843eaec7abff54000000001888f9334047c217f085fc57242be2d1210f085fc217f085fc215f16890878ba484fc217fbff5b43dc10000000006223e10bf8b84853c57242be2bd013f085fc4460a027e509014f085cfae7d730000000001810f9b6be779ee0000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,75),(2,38)] 0 45 52 0x42fe10bf8023e22305017f3085fc217f0857ce32229e10bfdfcbda52ec8000000003111f38a88af9c54457ce1a229e208a78ab4043c4a4a221e2515115f29080a79454457c4e1a02be715115f38a88af9c34453cd207e71ba400000000180bf842fe15b9ff7f7be8000000003120f28888a7842fe210bf9444453ca22229e1087842fe10bf842be711114f38888a78b84853eedcf503730000000001888f8c34453c61a229e10bf842fe650d114f0043c217f005fca1a229e6b1216f085fc216f085fe63c9bbc974000000001888f842fe2d1210f15c90af842fe2b9215f004fc010f25c90af946404fc216f35890b7c36b777dae8000000003111f085fcc4a42029e10bf942404fc217f085fc215f1689087dfdbdf52e28000000003111f088006c00360000000001811f845b631b6c62000000000c093c2adf76fba7d0000000006043e4b1013f11085fc5a2421e10bf842fe10bf9ac485bc217f15890b79efb4e4e660000000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,75),(2,38)] 0 52 60 0x35088a7842fe6a1114f35088a79c9405fcd42229e10bf842be10bf9a84453c114f085fc217fbf3736bd900000000006223e2d1210f352909f842fe69d114f1689087842fe00bf9a74453c5a2421e69d114f3352909fcbf1a77dac8000000003111f15c90af842fe6b1216f29888a79af404fce32027e2d1210f168908794c4453ca62229f0defddfda2000000000c447c217f16890879a54453c217f34a88a7842fe495114f34a88a79ac485bc260ba126fb713f6ffd80000000006223e2d1210f39488a7842fe729114f39488a78021e729114f085fe75dfe9ff54000000001888f857b6fdb7eda000000000c487c217f17e80bf842fe10bf8c6404fc215f15c90af9ac485bc1bfdaf5fb5c0000000006049e2d1210f085fc23db7edbf6c0000000006243f7b6779fa10000000000c447c217f29088a7842fe10bf8b44843ca42229e6cd011f29088a78021e10bf842fe26ed7c02fe521114f085bce42229e10bf93a23d7b2e0000000003111f085fc114f085fc217f25e809f9474453c210f28c809f9c34053c216f04b8edc56e30000000001810f9ceaf73bae8000000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,75),(2,38)] 0 60 68 0x15c90af8ae4857c017f25e809f92e404fc217f085fca32027e00a7842fe10bf8bd4a82b19caf0400000000181378ae4857e3e85fbdc54000000001888f842fe2d1210f25e809f89484053c210f085fc013f0857cc5a2421f37afec5baa000000000c447c217f168908792e4453c4972229e6b9114f35c88a79ae4453ebb9febfe64000000001888f842fe10bf9c9405fc5a2421e719013f085fc011f0857c96a229e4b5114f085feffd6d0f714000000001888f8b44843c217f25888a7842fe4b1114f085fc217f366808f92c4453c217f085fcca1a029e10bf8b44843c5a2421e5183e9e5ba000000000c447c217f085fcd5a229e6b9215f25688a7842fe24ad114f38680a79ab4453cd5a229e6dab9de7ba000000000c447c217f085fc217f366808f92a4453c217f29480a7802fe1087842be10c583162c48000000003022f085fe4fc3e9f754000000001888f842fe10bf842fe13257011f9294453c95a029e2210bf89294453ca22029e4a5114f16890879d5a8577ec8000000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,75),(2,38)] 0 68 74 0x2b9215f1689087842fe10bf992e404fc010f085fc017f25890b7842fe6b1216f085fc216f085fe23c9bbc974000000001888f842fe2d1210f085fc57242be4bd013f0043c96242de519013f085bc56242df0dadddfeba000000000c447c217f3129080a7842fe509013f0043c217f085fc5a2421f776f7d4f8a000000000c447c5a2421e2d1210f085fc2acff7ddfed0000000006049e22d1210f0857c5a2421e2d1210f168946edffbbce0000000003027f085fef5d8fbf470000000001888f842fe15c37ff96fe8000000003024f085fc97a027e10bf857dfcffff9a000000000c093c45a2421e719013f004fc5f2023e2d1210f15c90af842ff7469acdf8a000000000c447cd6242de10bf8ae4857c217f15c90af8b0404fc99a023e008792a4047ca32027e10bf842fe10bf842fe14c27613b088000000003121f36890878aa37d7c2c8000000003111f = true := by decide +kernel
  have h6 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,75),(2,38)] 0 74 77 0x10bf842fe4bd013f1118280bf98c04047c217f085fc215f0cffeff7f5700000000019137842fe7f2f694bb0000000000c447c217f1180ce39f35f9afcd0000000006443e2243fefdffdfa000000000c053c217f1085fc28beffd7dfd0000000006049e319013f0843c010f085fc217f0857c56242de2b9215f17090a7cdb9ea06e60000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,75),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.app (Cheap.HC.of h2) (Cheap.HC.of h3))) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.app (Cheap.HC.of h5) (Cheap.HC.of h6)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,75),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed75 : checkOwnerSeed 39 75 = true :=
  Free.cover_seed r39 (by decide) top75

set_option maxHeartbeats 0 in
abbrev top76 : Free.Cover 39 (Cert.seedSt 39 76) [23,11,13,5,7,17,19,29,31,37] := by
  have h1 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,76),(2,38)] 0 0 46 0x2d5210f085bc25cdddfbebc000000000624de2d5210f325c809f8021e4e5214f29280a78c2404fc5aa421e10bfa6b56ef75c0000000003111f16a90878b94853c3376eddbb740000000006045e4a1014f0053ca3a027e2d5210f16a90878b94853c57a42befb9f5b7278000000000c447c5aa421e2c1013f0043c93a42fe6bd215f16a90878b54843c257bf55ef8c000000000624defeddfbf838000000000c447c5ca429e2ed213f17290a78b0404fc5da427e213fffecf7ee0000000003027f176909f8b94853c3fbb77fe30000000001888f8b94853c5ca429e2bd215f25c80a78021e529014f29280a78c1404fc57a42be2d5210f085fc9f9fe7d6a0000000001888f8ad485bc5ba4bfff77ff68000000000c09bc5aa421e2e5214f16a90878b54843c010f29680a798021e4fd211f184809f8b94853c5aa421e2d5210f19aef4cdb00000000006223e2d5210f3085fc014f27290a79414047c217f28680a78b54843c217f176909fbfb3f6ab8c0000000003111f = true := by decide +kernel
  have h2 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,76),(2,38)] 0 46 53 0x2e5214f0453ca3a229e6bd215f17290a79474453ca3a229e50d013f28e88a79474453d64bff53ef0000000001888f8b54843ce32229e519114f25c80a78023e519114f35a809f92a4053c9ca429e2e9017f28c88a79494053ce3a021e630dd402fe2d5210f38c88a79c64453ce32229e2e5214f38c88a79c64453c5ca429ee7814b6000000000000c447ce2a229e6fd211f38a88a79bf4847ca2a229e515114f1127fefdfddf80000000006029e525014f16a90879454453cc76b7755ef0000000001888f8229e2e5214f25880a78b4405bce5a021e511114f28a80a79434053c56a42de62ed213f18888a7bfb5fe81ca0000000003111f17290a78027e50d114f005fc4a52029e0bfffbaf3fe0000000003026f380808f9ad485bc5ca429e70d114f16a9087bf74dcd9cc0000000003111f0857c5aa421e2e5214f160809f8b54843c49ca429e10af842be519014f0857c215f0857ce7bb702ef0000000001888f8b54843c5aa421e00a79334047c016f129280a78421e2d5210f182809f86ed54447e2e5214f16a90879ef3ae5a9a0000000003111f = true := by decide +kernel
  have h3 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,76),(2,38)] 0 53 61 0x37290a79294453cd4a229e4a5114f25288a79b0404fc93a42fe52d014f29280a78b54843c5aa421e971eabfd78000000000c447cd6a42de6a1114f35088a79284453ce5a021e6a1114f35088a79a84453c213f5fcfbd7a9c0000000006223e249d115f1124e90bf9a74457c37fffdeaafc000000000604feff3f92dff8000000000c05fc114f0853c114f0453c114f16a90878429e208a78429e10a78229e9e5a9b9f78000000000c447cdca429e6b5216f39688a78af4857cd6a42de72d114f29280a78421e1366b093f9cb4453c5aa421e6e5214f4caff4ff240000000006223e2d5210f39488a78b54843ce52229e729114f36080b78b54843ca5a029e525014f384809f842de729114f2ded51eebc0000000006223e6b5216f37290a78b54843cd6a42de00a78b54843cdca429e11bdedef6d60000000003121f37290a7bbb7e6dedc0000000003111f39088a7802fe2c1013f29088a788029e10878421e10879484453c210f17290a78421e721114f1170da110f176909fbde7944c0e0000000003111f = true := by decide +kernel
  have h4 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,76),(2,38)] 0 61 69 0x2c1013f0043c93a42fe6bd215f16a90878b54843c5aa421e2f523d7eb7bfd40000000006049efeddfbf838000000000c447c5aa421e2d5210f17290a78b0404fc5aa421e213fdfecf7fe0000000003027f17290a78b94853c3ebb77feb0000000001888f9af4453c972029e4bd114f29280a79c44053c5ca429e10b78b94dff77bffee00000000018907bf67faf65e0000000003111f35a90b79ae4453c5aa421e6b9114f16a90878021e52d014f30043c9fa423e309013f0453c5aa421e2d5210f19aef4cdb80000000006223e6b5114f30053c96a229e72d010f28a80a79434053c5aa421e6b5114f176909fbfb3f6ab8e0000000003111f35888a792f4053c017f10053ca52029e4b1114f005fc5ca429e6b1114f17290a7bf65d4df8e0000000003111f17290a78b94853c5aa421e6ad114f25688a792b4453c114f2dadfdffbc0000000006223e6a9114f25e80a792e4053c952229e529014f29280a79464053ce22029e729011f0857cd52229e6b5216f1184d6110f16a9087bf6774d10e0000000003111f = true := by decide +kernel
  have h5 : Cheap.hRange 39 9 [23,11,13,5,7,17,19,29,31,37] 3 [(3,76),(2,38)] 0 69 77 0x5aa421e2d5210f24e90bf845fddafeed0000000000c08fc5ca429e1386901379494053c5aa421e305013f31daddd77bc0000000006223e2d5210f17290a792c4053c5aa02de00bf8b94853ca2a029e50d014f35a90b798bb484fcd6a42debed7fa2728000000000c447c5ca429e4c1013f17290a792b4053c4a52029e0b7ffbaf7fe0000000003026f180808f9434053cd6a42de2e5214f16a90878b54843dbba6e6ce60000000001888f8b94853c5aa421e2e5214f160809f8b54843c49ca429e519013f17680bf9464053ca1a027e2d5210f16a908798f76e07de0000000003111f16a90878b94853c972029e4ad013f1004fc57a42be2d5210f6bcf5dffb40000000006223e2d5210f15a90b78b54843cc972027e00879394853ca4a029e309013f16a9087842fe9ad5bbdf70000000000c447c5aa421e2e5214f09fabbf7fff000000000181379284053c014f28e809f8b54843c5aa421e2e5214f15e90afbe67d6dcde0000000003111f = true := by decide +kernel
  have h : Free.Cover 39 ([(3,76),(2,38)].map (Fast.decS 39)) [23,11,13,5,7,17,19,29,31,37] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of h1) (Cheap.HC.of h2)) (Cheap.HC.app (Cheap.HC.of h3) (Cheap.HC.app (Cheap.HC.of h4) (Cheap.HC.of h5)))) (Cheap.CC.zero (N := 39) (U := [23,11,13,5,7,17,19,29,31,37]) (m := 3) (st := [(3,76),(2,38)]) (q := 5) (rest := [23,11,13,7,17,19,29,31,37]) (by decide))
  rw [Free.seed_map] at h
  exact h

theorem seed76 : checkOwnerSeed 39 76 = true :=
  Free.cover_seed r39 (by decide) top76


end A325480Modular

end

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H4_R1.H4 := by
  intro i hi hx
  interval_cases i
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
  · exact A325480Modular.seed71
  · exact A325480Modular.seed72
  · exact A325480Modular.seed73
  · exact A325480Modular.seed74
  · exact A325480Modular.seed75
  · exact A325480Modular.seed76
