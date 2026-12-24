import OMAReductions.R_oeis_a325480_R1_H3_R2_H2_R1

-- Credit: @mjkang-estrella
/-!
Width 30, seeds 22 through 36. At each node the search tries the
remaining prime choices and estimates both the cost of rejecting whole
classes of offsets and the number of surviving branches. The resulting
class checks and individual pivots are verified in consecutive ranges.

The generic Cert, Fast, Free and Cheap checkers with their soundness proofs
are from @adammcarter's width-36 verification (Apache-2.0).
Source: https://github.com/lefttosolve2/open-math-agents/blob/00755bb3479d5b02fa86412266a0d0368668cf27/proofs/oeis-a325480.R1.H3.R2.H3.R1.H3.lean
The modular reduction is by @parton69. All of the certificates below
the generic verifier are generated for the present range.
-/

open private A325480Modular.divisorChoices from OMAReductions.R_oeis_a325480_R1_H3_R2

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

def fcompat (T r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (T2,r2) :: rest => (fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2) && fcompat T r rest

def fcr (c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => false
  | known, (f,m,di,T,tb) :: rest =>
    (fun r => bif Nat.blt r T && fcompat T r known then fcr c ((T,r) :: known) rest else true)
      (frank c f m di T tb)

def fallK (g : ℕ → Bool) (q : ℕ) : ℕ → ℕ → Bool
  | 0, acc => g acc
  | e+1, acc => g acc && fallK g q e (Nat.mul acc q)

def fall (f : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => f acc
  | (q,e) :: rest, acc => fallK (fun a => fall f rest a) q e acc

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

def fvalid (N j : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (_,i) :: r => !(Nat.beq j i) && Nat.blt (fdist j i) N && fvalid N j r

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

theorem fallK_eq (g : ℕ → Bool) (q : ℕ) : ∀ (e acc : ℕ),
    fallK g q e acc = (List.range (e+1)).all fun k => g (acc * q^k)
  | 0, acc => by simp [fallK]
  | e+1, acc => by
    rw [fallK, fallK_eq g q e, List.range_succ_eq_map (n := e+1), List.all_cons, List.all_map]
    simp [Function.comp_def, pow_succ', mul_assoc]

theorem dc_nil : A325480Modular.divisorChoices [] = [1] := rfl

theorem dc_cons (p e : ℕ) (rest : List (ℕ × ℕ)) : A325480Modular.divisorChoices ((p,e) :: rest) =
    (List.range (e+1)).flatMap fun k => (A325480Modular.divisorChoices rest).map fun d => p^k*d := by
  rw [A325480Modular.divisorChoices]

theorem fall_eq (f : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
    fall f l acc = (A325480Modular.divisorChoices l).all fun d => f (acc * d)
  | [], acc => by simp [fall, dc_nil]
  | (q,e) :: rest, acc => by
    rw [fall, fallK_eq, dc_cons, List.all_flatMap]
    congr 1; funext k
    rw [fall_eq f rest, List.all_map]
    simp [Function.comp_def, mul_assoc]

theorem fcompat_eq (T r : ℕ) : ∀ known : List (ℕ × ℕ), fcompat T r known = compatibleWith (T,r) known
  | [] => rfl
  | (T2,r2) :: rest => by
    rw [fcompat, fcompat_eq T r rest]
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
  | [], known => by simp [fcr, checkedRanks]
  | t :: rest, known => by
    show fcr c known ((PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,
      PreparedTest.period t,PreparedTest.table t) :: rest.map tup) = _
    rw [fcr, checkedRanks]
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
    rw [fvalid, fvalid_eq N j r]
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

def fbits : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, j, m => bif fbit m j then j :: fbits n (Nat.succ j) m else fbits n (Nat.succ j) m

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

/-- Read n class checks: digit k (pivot index), then an 80-bit mask of offsets. Returns the union mask. -/
def hcls (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, acc, c => some (acc, c)
  | n+1, acc, c =>
    match st[Nat.mod c 16]? with
    | none => none
    | some pv =>
      (fun m => bif fclass N st rest pv C (fbits 80 0 m) then
          hcls N st rest C n (Nat.lor acc m) (Nat.div (Nat.div c 16) 1208925819614629174706176)
        else none) (Nat.mod (Nat.div c 16) 1208925819614629174706176)

/-- Children of st by prime p, offsets j..j+n-1, skipping offsets in mask. -/
def hkids (N p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) (mask : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid N j st && !(fbit mask j) then
      match f ((p,j) :: st) c with
      | none => none
      | some c' => hkids N p f st mask n (Nat.succ j) c'
    else hkids N p f st mask n (Nat.succ j) c

/-- One node. Digit 0, m: place prime m, every child below. Digit 15, m, n, n classes: place prime m,
class-covered children skipped. Digit k+1: dead by pivot st[k]. -/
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
  | 0, j => by simp [fbits]; omega
  | n+1, j => by
    rw [fbits]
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
      cases hf : fclass N st rest pv C (fbits 80 0 (Nat.mod (Nat.div c 16) 1208925819614629174706176)) with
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
              have hx : Nat.mod (Nat.div c 16) 1208925819614629174706176 < 2^j :=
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
    rw [hkids] at h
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

private theorem remaining : ownerRemainder 30 = 23 :: [11,13,5,7,17,19,29] := by decide

set_option maxHeartbeats 10000000 in
private theorem r22_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,22),(2,29)] 0 0 23
      0x00000006ffffdf980000314f344432300000007fdffcf9ffff7214f300000002421210108484200000005bdedcf0f7b7b021f35000000001fffdf9effff210f33000000000001df9ffff7214f30000000679dec71cef73112f244500000001bf7fdfb60000213f1500000001f7efdfb74000312f43335400000001ff7fdf37ffdf213f500000001dfffdf97ffff210f12200000000ff7fdfb2ffbf310f33330000000033ded711ef7b112f222233000000000ff7dfbfbdff111f40000000000005000180020000000007bf8fbfc600323f3335200000000077fdfbbdfdf213f333300000000039ed7b9cf7b112f2433435300000000017fdfaff7fd014f3240000000001f7dfbef5ff211f330000000000ffdfbff3f7214f320000000001c6d7ace37b112f222233000000000007dfbffdbf111f000000000007dfbfffdf114f2000000000001dfbffff7115f1000000000000dfbffff3115f231320000000000001fbfbdfe211f320000000000001fbff7f6214f0000000000001fbffbfe014f3300000000000017b9a37a112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r22_23 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,22),(2,29)] 0 23 31
      0x2243330000000bf7ef9fbf7efc113f44333333330000000f7bdec7bdef73112f44330000000fbf7fd7bffc00114f34540000000fefff97bffbfe113f33333330000000f5b5e97adaf5b112f300000007ffffdbbfffff116f0000000effffddb80000110f3344540000000ffbffcdbffeff113f3540000000ffbffdd3ffeff113f333330000000e7bdec53def73112f444433333330000000f7bdcd6bdee7b112f44443540000000ffeffcf3fffbf113f33333330000000f7bdcc73dee73112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r22_31 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,22),(2,29)] 0 31 37
      0x230000000f7fefdfb40000113f34200000007ffe7dfbfff80215f240000000fbfebdfbfef80313f4430000000fefefddbfff80014f333330000000b7bc2d5bde900112f200000007fff7dfbfffc0116f300000007fffbdfbfffe0116f20000000bfffddfa00000113f40000000efffddfb80000314f2243230000000ffbfddfbfa000114f30000000ffdfddfbfb000114f30000000efefddfbff800314f444200000007ffeddfbfff80215f250000000bfff5dfbeffc0113f30000000ffdf9dfbfffe0214f440000000ffffd5fbfffb0310f4434320000000feffdddbfffb0014f320000000efffddebffbf0314f30000000ffdfddf3ffff0214f333500000000dffddfbbfff0210f42000000007ff5dfbdfdf0211f354000000001f7ddfbf7fd0213f333333343332030000000afffedfa00000314f24443320000000efffeddbffbf8314f34330000000b7aded5bd6f78112f44330000000fe7ff5fbbc000111f3344320000000ffbff5f3fffec014f500000000dfff5fbbfffc210f33330000000e73de5739ef78112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r22_37 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,22),(2,29)] 0 37 45
      0x300000007efff5f800000111f210000000eefff5fb80000111f22125150000000be5efdfbf0000313f0000000fef7fdfbf8000014f20000000faffedfbf8000314f250000000fafffd7bf8000314f520000000febffdbbe8000311f520000000febffdf3e8000311f500000003afffdfaf8000314f00000004897e932f8000215f2440000000bf7efdfbf4000113f50000000ff3ffdfbec000111f3340000000080410800200020000000f739ed7b9c000122f40000000fddffdfbf0000114f433400000003fdffdfaff000214f430000000f59ded7ade000112f0000000040020820000030000000f9efdd79f0000124f0000000fdeffdfbff800110f433430000000484000a0200002000000097b5ed4bdec00122f0000000408100000800010000000bf3afdfbf6000222f33000000007dbfdfbdfe00214f30000000080018800000020000000f7b9e57bdee00122f30000000e7fdfdfbc0000314f30000000005014002900020000000f7ade97bd6f00122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r22_45 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,22),(2,29)] 0 45 59
      0x333000000048400020000002000000037bded5800000122f450000000b9fffdfa00000313f433110000000bf7ef9fa00000212f40000000b5bde97a00000112f50000000cf7ffdfb00000314f330000000080410800000020000000d739ed7b00000122f33000000000e210000000020000000e71ded7b80000122f341440000000f7bdad7bc0000112f4150000000fb7ff9fbc0000011f40000000bb7efdfbe0000113f330000000086200003000020000000f59ded7bc0000122f = true := by decide +kernel

private theorem seed22 : checkOwnerSeed 30 22 = true := by
  have h : Free.Cover 30 ([(3,22),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r22_0) (Cheap.HC.of r22_23)) (Cheap.HC.app (Cheap.HC.of r22_31) (Cheap.HC.app (Cheap.HC.of r22_37) (Cheap.HC.of r22_45)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r23_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,23),(2,29)] 0 0 13
      0x433330000000003ffcf7feffe210f30000000003ffdd7fefef214f30000000003ffde7feffe315f20000000003ffdf5feffe210f30000000003ffdf77efef214f30000000003ffdf7befef214f30000000003ffdf7deffe210f430000000003efdf7f6bff211f333000000000007df7fefcf214f2230000000000001f7fefbe213f0000000002bd8c514ec6112f20000000001ffdf7ff7ef115f00000000000fdf7ffbbf111f0000000000ffdf7ffbbf114f400000000005fdf7fed00313f400000000007f9b7ffdfe113f200000000007fdf7efdbf213f200000000005f9f7efdfb113f3300000000003f9f7ffeee214f322200000000003fd56ffebf114f3200000000003fdf7efefe210f33000000000007df7ffecf214f300000000003d8f6aded7112f33333300000000001dcf7bde77112f0000000000000210842020000000000001d6f7b9e021f00000000000fdf7fffbe110f223000000000001df7ffff6110f31333000000000000cf7bdef3112f3310000000000005d7fffbd014f311220000000000004f7f7ff9011f20000000000005f7fdbfd211f20000000000005f7fefbd213f320000000000005f7ffb7d211f20000000000005f7ffbdd211f0000000000005f7fffed214f310000000000001f6ffffc114f0000000000000d784e44112f30000000000001f7bfffe210f3310000000000001f7fffe6214f0000000000000f7bdef6112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r23_13 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,23),(2,29)] 0 13 27
      0x511500000007efdf9b000000213f0000000fffffdb7fffff116f330000001f6fffdd7c0000114f3433333330000001e77bdcd3bdef7112f511100000007efdf9e000000213f0000000fffffde7fffff116f0000000fbfffdf3e0000013f30000000fbfffdf3ffffe110f24300000003fbffdf6fffef115f34200000001fbbfdf77fe00214f33333300000000f7bdcf73def7112f4400000000ffdfdf7bfb00314f53300000000fbff9f7bfbee314f53000000003effdf7affbf213f2200000000efdf9f7afdfb113f232000000003fefdf7efbff111f443333000000001fffd77f7ffe210f3000000001fffdf3f7ffe210f53000000001bffdf777fef214f333320000000007bdc7335ef3112f3000000000fffdf7fbffe110f4340000000007fddf7fcff0313f3340000000007fbdf7f5fff014f330000000006bdcf7b5ef7112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r23_27 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,23),(2,29)] 0 27 34
      0x40000001fbffddf7ffff0110f30000000fdffedf000000111f0000000ffffedf7ffff8116f44333350000001efffe5f7fbff8113f345200000000feff5f7bffbc213f334400000000000f5f7ffb7c211f340000000ef7bc477bde70112f10000000ffeff9f000000214f0000000fffff9f7ffffe116f0000001effffcf780000314f343432000000003fffcf7effdf110f3330000001ef5bdcf7adef7112f44430000001ffbffd77fe000214f33540000001feffed77ffbf8113f3330000001ff7ffd67fffdf014f33333400000000001fd77ffb7f113f30000001c73bcc639de77112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r23_34 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,23),(2,29)] 0 34 38
      0x330000001affdfde780000111f4333443330000001eb79dcf5bde00112f2220000000fff6fdf7ffc00215f43333330000001ef72dcf7b9e80112f232443433320000001fbff7d77ffec0014f3333430000000e6795c733cec0112f3150000000efdfbd7000000112f22300000015fffbdf700000113f300000016fffbdf780000113f30000001f3ffbdf7c0000313f224442420000000fff7bdf7ffc00310f3500000017ffbbdf7dfe00113f4340000001ffff3df7ff7c0110f3340000000ffffadf7fffa0310f30000001ffbfb5f7fffe0214f3340000001ffbfbcf7effe0311f30000001ffbfbd77fffe0214f3340000001fbffbdd7fefe0313f4340000000fbffbdf3fefe0313f45200000003fefbdf6fffa0213f34333433333333320 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r23_38 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,23),(2,29)] 0 38 45
      0x10000000feeffdf000000214f0000000fefffdf7f8000116f33220000001df7e7df7fc000211f3430000001ef7b5cf7bc000112f0000000ffbffdf000000215f0000000ffbffdf7fe000116f33343200000017fdfedf7fd000014f3430000001ef5bccf7bd000112f0000001efeffdf780000113f44433444440000001ee63dcf739800112f23343430000001ef73dcf7bdc00112f24333340000001effbfdb7ffa00314f3300000016f7bdcb7bde00112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r23_45 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,23),(2,29)] 0 45 59
      0x0000000fffffdf000000116f300000017bfffdf400000110f3343430000001af5bdcf600000112f430000001dfbffdf700000014f110000001dffcfdf700000211f310000001dfbffcf700000214f0000001cf39dcf700000112f330000001efdffdf380000014f330000001effff5f780000314f40000001ef5bd4f780000112f310000001f77ffde7c0000014f450000001f3fdfdf7c0000313f34340000001e779ccf780000112f34330000001fbfffcf7e0000210f40000001eb7bdcf7a0000112f30000000edfffdf000000314f4110000001ddbffdf700000310f444420000001ed7ffdf7f0000314f420000001eddffdf7f0000314f120000001fdf7fdf6f0000014f20000001fdfbfdf770000014f1420000001f9ff7df7f0000313f120000000fdffddf7f0000014f20000001fdffedf770000010f41110000001fdeffd77f0000010f1440000000084210802000030000000f5bded73d0000021f414445550000000017efdf3e0000312f00 = true := by decide +kernel

private theorem seed23 : checkOwnerSeed 30 23 = true := by
  have h : Free.Cover 30 ([(3,23),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r23_0) (Cheap.HC.app (Cheap.HC.of r23_13) (Cheap.HC.of r23_27))) (Cheap.HC.app (Cheap.HC.of r23_34) (Cheap.HC.app (Cheap.HC.of r23_38) (Cheap.HC.of r23_45)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r24_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,24),(2,29)] 0 0 15
      0x24334330000000007fddeffdfd0214f330000000007ffdaffdfdf214f20000000007ffdebfdffd210f330000000007ffdefbdfdf214f220000000007dfdefed7ff211f20000000007ffdeff5ffd210f33300000000003fdeffdedf214f300000000000fdeffdf9f214f330000000000005effdfdd214f0000000004395ab21cad112f22223300000000001fdefff6ff111f34333000000000007deffff5f113f300000000001b9ef7bd4f112f2340000000000079efff7de211f3000000000007defbffdf214f3000000000007defffbdf214f330000000000039ef3b9cf112f333000000000003def7bdef112f3000000000001deffffd7115f41000000000000d6fffefb014f1000000000000daffffdb214f2000000000000debff7fb211f3112000000000000deffdfdb214f20000000000005effeffb014f2000000000000cefffdfb014f2000000000000defff6fb211f000000000000deffffdb214f310000000000005ef7fff9113f00000000000092b38cc9112f30000000000005efff7fd111f10000000000001efff7fe111f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r24_15 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,24),(2,29)] 0 15 26
      0x30000003defffdcf00000114f433320000003f7ffedcfffff8210f320000000ff7ffdcbfffdf214f333400000000001fdcffff7d210f30000003d6f7adcb7bd6f112f10000001dfbffde700000311f3500000009000480024000000000016f9fb5e7da000223f0000001ffdffde7ff000213f3343000000000080080100501000000007f7fd67cffaf320f2000000003fffde7efffe110f3300000000001fde7fff7f213f30000001de97ade74bd6f112f243500000007fbffdedee000311f334300000007ffffd6dffffe315f3430000000077ffdeddffdf214f33200000000000fdedfffbd210f31000000000000dedefffb114f00000005eb7b56d5bdab112f222320000000077ffdefdffdf115f33000000003fdfdefef7ff111f433000000001fdfdeff7b00314f33000000001fffd6ff7eff014f3000000001fffdedf7ffd210f3353120000000001fbdebf6ff7114f333000000000000deff7fdb214f000000000f5bd6d72deb112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r24_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,24),(2,29)] 0 26 35
      0x232330000001feffbdeff0000114f44320000001ff7fbde7fffc0214f3330000001cef7bce77bde0112f2222224222240000003ffbfd5efefff0311f240000003ffffdcefffbf0110f123000000077ffddedffff0210f333333330000002864f50c9ea190115f4333400000037fffadeffdfe0114f4333330000003def7a5ef7bda8112f343433330000003def7b5ef7bdec112f430000003f7fff9efffffc110f30000001ff7ffce000000215f0000001fffffceffffff116f210000001dfeffd6f00000111f443420000003f7ffed6fffff8210f32000000007fffd6fdfffd210f3300000000001fd6ffff7f213f30000003deb7ad6f5bd6f112f430000003f7fffdafffffd110f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r24_35 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,24),(2,29)] 0 35 41
      0x43330000003efeefdefff800314f340000001ffefbdeff7800014f3330000003dee6bdef7b000112f2350000003eff7fdeb80000113f44330000001fff7fdcfffc00215f344300000038e77bdc73bc00112f224434430000002fffbfcefffe00310f43330000001dee39cef73c00112f30000001ff7dfde000000215f0000001fffdfdeffff00116f30000001ff7efde000000215f0000001fffefdeffff80116f4242230000003efff7deb80000111f20000003fbff7defe0000313f430000003feff7defe8000114f330000003ffbf7defee000114f250000002ffdf7defbf000113f40000003ffef7deffe800110f443250000002fffe7defbff80113f350000003f7ff5deffffc0210f4344320000003fbff7d6fffec0014f43320000001efff7de7ffbc0314f3300000007f7f7dedfffc0214f3433330000000017f7deff7fc0214f33333334320 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r24_41 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,24),(2,29)] 0 41 48
      0x3320000002f7dffdefc0000310f320000001f7ffbdefc0000014f30000003d6d7bdef40000112f40000002fbfffde800000313f00000037bfffdec00000313f444441140000003fb7ff9efc0000010f1411120000003bbfdfdefe0000010f11110000003fbffedefe0000313f140000003fbfffcefe0000313f44444400000007bbffdede0000310f500000003bfdfdeee0000013f300000000bfffdef60000314f45000000003bffdefc0000310f00334340000003dcf7bdef70000112f23320000001fefdfdeff8000215f330000003fafffd6ff8000014f30000002def5bd6f78000112f43343330000003de73bdef78000112f34344440000003deb7bdef5a000112f43440000003ffdf7defff000213f30000003efdfbdefff000314f4440000001ded73cef7b000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r24_48 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,24),(2,29)] 0 48 59
      0x341410000001effffce000000314f0000001def7bce000000112f34442200000027ffbfdc800000011f30000002de73bde800000112f00000027ffffde800000310f100000035ffff9ec00000014f3143100000037bfffd6c00000014f00000025ef5bd6c00000112f10000002bffdfde800000111f3420000003afdffdee00000314f420000003bbffbdee00000313f10000003bffdfd6e00000211f00000029ed7bd6e00000112f44340000003dee7bdef00000112f410000003eb7ffdef80000214f333330000003caf7bded00000112f = true := by decide +kernel

private theorem seed24 : checkOwnerSeed 30 24 = true := by
  have h : Free.Cover 30 ([(3,24),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r24_0) (Cheap.HC.app (Cheap.HC.of r24_15) (Cheap.HC.of r24_26))) (Cheap.HC.app (Cheap.HC.of r24_35) (Cheap.HC.app (Cheap.HC.of r24_41) (Cheap.HC.of r24_48)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r25_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,25),(2,29)] 0 0 11
      0x333330000000000001dfffbfe114f0000000000f79def7bde112f334334300000000003fddf7fdfe014f3200000000007fddffbdbf214f300000000007fddfff5bf214f3100000000000fd9fffdbf113f330000000000671de7319e112f311300000000003f9dbffaf6314f300000000003fddeffefd014f3330000000000001dfffefe113f0000000000379def7ade112f300000000001fddffff7b110f00000000000fddffffbf115f3332000000000007ddffcfdf211f000000000007ddffefdf211f000000000007ddfffbdf014f30000000000079def4bde112f2410000000000015dffbff4013f10000000000019dfffbf6314f2000000000001cdfffdf7014f11000000000001d9fffdf7013f111000000000001000408100000000000000dddbf7e7222f000000000001ddeffff7013f1111112000000000001ddfedff7310f12000000000001dcfff7f7010f12000000000001ddbffdf7010f11000000000001ddffffb7014f2000000000001ddfffbd7314f11000000000000ddf7fff3013f00000000000004210840300000000000059def7b5021f10000000000001dfdfff6013f003000000000000d9fffffb210f000000000000dcfffffb210f111000000000000dddbf7eb212f333311000000000000ddfbf7eb212f0000000000005dfffff9110f300000000000098cf7bc8112f3313330000000000001def7bdc112f30000000000001dfffffa110f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r25_11 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,25),(2,29)] 0 11 24
      0x430000001fefffdd7fffbf115f3000000000000080210802000000000000d5bdef7b021f0000000effffddbffffb110f2433333330000000000001deffffc114f00000003def79def7bde112f4300000000ffffddf7fffb110f2333333333000000005ef79ded7bde112f443333322000000001ef79dee7bde112f45000000001bbfddff7e00213f433000000000081000408100000000001f7ed5fb77ef222f000000000084001000020000000001f7bdd6f7ffd124f3530000000003ffddff5eff213f30000000003ffddff6eff213f3322000000001e97956f4bda112f433344344000000000fb7ddffafc0211f33000000000ffdddffbfb0214f33000000000fffd5ffbfbf214f3000000000fffdd7fbfbf214f42000000000fbfdddfafff211f34000000000fefddfdbfff014f2000000000fffddfebffb210f4000000000ffbddff3fff014f530000000003ffddff9eff213f50000000003ff5dffafff113f30000000001fdddffb7ff114f3300000000007fddffbdbf214f00000000000100040810100000000003eddfbb6ef222f3000000000005ddffbfdf114f1000000000003ddffafef211f30000000000005dffbffb113f2000000000801954c00ca112f230000000003bfddffefff111f3440000000001beddffe7f8211f20000000001dfddfbf7ff014f3000000000003dcfff7ef111f00000000017eddfbf7ef113f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r25_24 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,25),(2,29)] 0 24 34
      0x43330000007dbffddde00000111f550000007bdffdddfe0000113f330000006ffdfdddffb000114f34240000007bffedddfeff80113f3340000007efff9ddfffbe0314f44320000003efffddcfffbf0314f3333333300000071dc6198ee31d0112f10000003ffbfedc000000214f0000003ffffeddfffff8116f31110000001fbf7e5c000000213f0000003fffff5dfffffc116f10000003ffbff9c000000214f0000003fffff9dfffffe116f50000007bdfffcde00000113f350000007fddffcdfff000113f34240000007efffbcdfffbe0314f332000000003fffcdfefffb210f33400000000007fcdfffdfb210f330000007bdcf38dee79de112f51110000001fbf7ed4000000213f0000003fffffd5ffffff116f10000003fdfffd8000000114f10000007bf7ffd9e00000113f434335400000007fbffd9dffeff213f33333000000000003d9ffff6f114f30000003b9ef799cf7bce112f310000003effffdcfffffb110f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r25_34 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,25),(2,29)] 0 34 38
      0x33443340000007bffdf5dffef00014f33434100000000009fddffeb00211f0000007bced71de77b00112f222230000005bffefdde00000114f30000005dffefddf00000114f22222330000007df7efdd7fc000111f22240000007dfeefdd7ff800111f250000007fffafddffde00110f50000007fffcfddffdf00110f1200000008420084210800000000077bded59def780122f2220000007ffbef5dfeff80311f120000001084210042108010000006f7bced5bdef00022f2320000003fbfefdcffef80314f30000000fffefdd7fff80310f400000002108401084200200000005ef6bdcd7bd80322f44455000000003fefddfdef80314f5000000003befddfeff80311f24450000000003efddfeef80311f450000000000efddfefb80311f4445022230000007febf7ddffe000214f340000007fffd7ddffef00110f4320000000feff7ddbfff80214f340000000003f7ddffeec0213f3300000072fb97dcbee5c0111f22330000007ffb7bddfffc00213f4333333330000007bde639def33c0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r25_38 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,25),(2,29)] 0 38 47
      0x0000003fbfffdc000000114f0000003fbfffddfe0000116f30000007edfffddff0000110f4310000007e6fffddfc0000210f30000007fe7ffddff8000214f3344440000000eefffddbf8000210f4440000005b46f68dab0000112f30000003ff7ff9c000000111f0000003ff7ffddffc000116f34333430000007bdaf79def6000112f23430000007fedffddff8000214f3443550000007fbdffd9ffe000313f30000002ffdffdcfff000310f3500000001f9ffddf7f000213f400000071ccf718e77000112f330000001ffeffd4000000111f0000003ffeffddfff800116f330000002fff7fd8000000111f0000003fff7fddfffc00116f10000003ffbbfdc000000214f0000003fffbfddfffe00116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r25_47 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,25),(2,29)] 0 47 51
      0x33430000007bdef79de00000112f10000003dfffedc000000113f30000007dbfffddf00000313f410000003defffddf00000215f320000007dbf7fddf00000313f20000007cffefddf00000314f343500000005bfffddd00000313f4000000398e671dc00000112f10000003efbffdc000000213f34344340000007effff9df80000314f4500000002fbffdde80000311f0000003a9cf39dc80000112f210000005f7fff9d000000114f22150000007b7ffbddc00000111f210000007e7fff9df80000114f50000007f3fffdcfc0000110f4210000007f77ff9dfc0000114f0000007f7bffddfc0000014f1111220000007f7fdbdddc0000111f111220000007f3ffdddec0000011f220000007f7bff5dfc0000311f110000007f7fff8dfc0000114f50000007f7fffd4fc0000110f410000003f7fff9cfc0000114f50000001f3fffdd7c0000314f4000000021084010800002000000056f7bdcd40000322f44450 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r25_51 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,25),(2,29)] 0 51 59
      0x43144111120000003dffefdc000000010f1200000037fffedc000000014f10000001e0a669c000000110f1110000005bbf7edd000000212f10000005f7bffdd000000213f413310000005fbfffcd000000313f0000005b5ef78d000000112f0000006bffffdd800000310f30000006fefffdd800000014f34430000006bcef71d800000112f4500000075bfffddc00000313f3143100000077efffd9c00000214f300000071def798c00000112f = true := by decide +kernel

private theorem seed25 : checkOwnerSeed 30 25 = true := by
  have h : Free.Cover 30 ([(3,25),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r25_0) (Cheap.HC.app (Cheap.HC.of r25_11) (Cheap.HC.of r25_24))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r25_34) (Cheap.HC.of r25_38)) (Cheap.HC.app (Cheap.HC.of r25_47) (Cheap.HC.of r25_51)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r26_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,26),(2,29)] 0 0 14
      0x34334300000000077fdb7fdffe211f333330000000000005bffdffc211f0000000005af5b5ed7bd112f330000000003fedbffeff8313f333300000000001fdbffef7f214f330000000001ee5bdee73d112f330000000001ff5bfff77c214f30000000001ffdbdff5ff213f20000000001ffdbfdf77f214f33100000000000f9bfff3bf114f30000000001ef5bdcf7bd112f000000000000108421002000000000001cb7bdaf7021f0000000000ffdbfffbf7110f233200000000003fdbdffe7f214f333300000000000053fffefd114f00000000002f5bdef6bd112f2240000000000079bffdfde211f1112000000000007dbffdfde211f13000000000007dbffff5f014f0000000000078abfd55f114f31000000000002dbffdfe8211f10000000000035bffefec313f1000000000003d3fffeef014f1000000000003dbbfff6f214f2000000000003dbdfff6f214f3000000000003dbefffed014f2000000000003dbf7ffee014f12000000000003dbffbf6f214f2000000000003dbfff76f214f2000000000003dbfffee7210f000000000003dbffff6f214f33000000000000db7fffeb114f1110000000000005bff6ded313f0000000000005386b629112f000000000001dbfffff7110f3312000000000000dbfff77b214f330000000000005bdef7b9112f210000000000001bfffff6110f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r26_14 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,26),(2,29)] 0 14 22
      0x43445500000007bfff5bdfeffc313f5300000007dfffdb9fff7f214f3333000000073def5b9ef7bd112f433333331110000000000005be7efdd212f00000003bdef5bcef7bd112f333343000000008102000010200000000017efdd3f7efdf222f3200000001ffffdbe7fff7210f3300000000001fdbf7ff7f214f313000000000000dbf7efdb112f3000000019dee53c6f739112f34333322200000000bdef5bdaf7bd112f23000000003fffdbfefff7110f4433433000000001fff5bff7ff4210f3000000001fffd3ff7eff014f4000000001fffdb7f7ff7210f3000000001fffdbbf7f7f214f3000000001fffdbdf7f7f214f4000000001fdfdbfb7fff014f2000000001fffdbfd7ff7210f3330000000000ffdbff7b7f214f300000000003fdbff7e7f214f32220000000011e5531872a9112f433433000000000fffcbffbf7f214f32000000000fffdbfbbff7210f33300000000007fdbffbd7f214f330000000000015bffbff7113f30000000000005bffbf7d214f0000000005eb4bdab5b5112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r26_22 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,26),(2,29)] 0 22 30
      0x45000000eeffffcbf80000310f3000000fff7ffcbffc000213f34433335200000000dfffcbfbf7ff113f333333000000f6b52f4b5a97bd112f2000000e7ffffd3c00000310f432000000ffbfbfd3fffe00114f33333333000000f7bdaf53ded7bd112f2100000037f7ffdac00000213f3333333310000000000005affff7d113f00000037bdef5adef7bd112f2350000000ddfffdbb00000214f4420000000fdfbfdbbffe00214f33530000000f7fffcbbffdff014f530000000fdfffdabfff7f214f3330000000007ffdbbfdf7f214f30000000001ffdbbff5ff213f3000000000001dbbffff7114f30000000000005bbffdfd111f00000005bdaf4a9ed7b5112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r26_30 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,26),(2,29)] 0 30 36
      0x3000000b7fff7dbc00000114f333000000bff7f7dbfec000114f33433334000000f7b5e75bdaf780112f222343333000000f7bdeb5bdef7a0112f34343343333000000f3bded59def7b0112f3000000f7bffedbfe0000114f2220000007ffdfedbfff000215f113333333000000ff94feca7fe538114f44000000fdffff5bfffff4110f4435000000ff77ff9bffc000113f333434200000000ff7f9bfbdffe211f33344000000d7b5ef0bdaf7b4112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r26_36 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,26),(2,29)] 0 36 40
      0x1000000bfdf7fda000000214f222332000000ffdf7ddbfffc00214f330000000fff7fdb7ffc00310f333000000b6bd6d5b5ef400112f2443350000007fffafdbfdfe00014f34000000ffbfbddbffee00313f34433000000f7b5ad5bdaf600112f31300000077efdf98000000112f3000000bfdfdfda000000214f33000000dbffdfda000000111f233000000f3ffdfdac00000111f43000000fcffdfdbf00000314f33000000fbbfdfdafe0000111f3000000feefdfdbff8000314f000000fff7dfdbffc000213f3000000fefbdfdbffe000314f3442000000efffdbdbffff00310f3000000ffdfdedbffff00214f320000007fffdf9bffff00215f32000000ff7fdfcbfffd00014f32000000ffbfdfd3fffe00014f330000003fdfdfdaffff00214f3334340000000003dfdbfeef00311f33400000000005fdbffed00313f00000001a1c200d0e100112f5000000d7ffefdbc00000113f3430000007fffeedbffff80215f34333000000f7bdee5bdef700112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r26_40 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,26),(2,29)] 0 40 48
      0x10000007f7ffbd8000000111f334332000000ef7fff9bfc0000310f4000000773def1bdc0000112f000000dfbfffdb000000113f3334000000ffbfffcbfe0000313f3000000d7bdef4bde0000112f3000000ff5fffdbfc0000214f320000007fdbffdbff0000215f3344344000000f719ef5b9c0000112f3000000ffafffd9fe0000114f000000ffcfffdbff0000214f5000000ffe7ffdaff8000014f20000007fedffdbff8000215f1133000000ff84ffca7f8000114f30000007ff7ffdbffc000116f30000003ffbffda000000111f244333434000000b7a9ef5bd6e000112f3000000fdfdffdbfff000110f3000000fdfeffdbfff800110f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r26_48 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,26),(2,29)] 0 48 55
      0x1000000b7fffeda000000014f320000003ffbffda000000311f143000000b7b9ef5a000000112f1000000d6ffffdb000000314f4332000000cffffddb000000014f3000000d7bded5b000000112f43111000000ebf7efdb800000012f3000000e7bdef5b800000112f300000077ffffdbc00000116f432000000fbddffdbe00000214f333000000f3bdef5bc00000112f342000000fdfdffdbb00000014f43334000000f5bd6f5ad00000112f43000000befff7da000000014f000000deffffdb000000314f444000000fcffffdbf00000314f11000000fedfffdbf80000314f1000000feefff5bf80000010f1111000000feff7fdbf80000314f122000000faffdfdaf80000010f000000feffefdbf80000314f1414000000feffff5bf80000013f000000feffff9bf80000314f44410000000408100040000000000001af7efdb380000322f0000000effffdbb80000314f500000006ffbfdbd80000013f4500000000bfffdbf00000313f00 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r26_55 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,26),(2,29)] 0 55 59
      0x111111111110000007fdffed8000000011f10000007fefff58000000011f00000024f79258000000114f = true := by decide +kernel

private theorem seed26 : checkOwnerSeed 30 26 = true := by
  have h : Free.Cover 30 ([(3,26),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r26_0) (Cheap.HC.of r26_14)) (Cheap.HC.app (Cheap.HC.of r26_22) (Cheap.HC.of r26_30))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r26_36) (Cheap.HC.of r26_40)) (Cheap.HC.app (Cheap.HC.of r26_48) (Cheap.HC.of r26_55)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r27_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,27),(2,29)] 0 0 13
      0x3330000000003ff57ffebfc314f30000000003ffc7ffedff014f30000000003ffd3ffeeff214f333300000000000f57ffefbf114f1000000000001d7ffebf7213f320000000003de43bdef31112f33320000000001ffd7fdf6ff214f3330000000001ded7bde77b112f3000000000003d77ffbef014f0000000000ffd7fffbef110f22300000000001fd7ffff6f110f33133300000000000ed7bdef3b112f1000000000006d7fffed8214f1000000000007c7fffedf214f1000000000007d3ffff5f014f1000000000007d5ffff9f014f32000000000007d7dffedf214f2000000000007d7f7fedf214f3122000000000007d7ff3fdd211f3000000000007d7fffbdf014f31000000000001d7fffed7214f3000000000000d7fffedb214f100000000000057ffbfdd211f100000000000017fffede214f000000000006c1946b50112f3312000000000003d7ffeeef214f33000000000002d7bdef6b112f3100000000000197fffbf6213f3312000000000001d7ffbef7214f331000000000001d7fffbd7213f300000000000097bd2f53112f3000000000000d7ffffeb110f300000000000057effffd014f100000000000057fdfbfd213f300000000000057fffbfd014f3300000000000057adeb79112f100000000000017ffffee110f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r27_13 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,27),(2,29)] 0 13 22
      0x2334333333000000037bded7adef7b112f3333344300000001bfffd6f7feff214f3400000001ffffd7e7ffef210f3333000000000007d7f7ffdb113f3000000015bde96a5ef5b112f300000000ffffd7fbffef110f4433343000000003fffd7ddfeff214f333000000003bded79def7b112f443343432000000003fffd3fefeff214f3000000003fffd6fefeff214f3423000000003effd7debffd211f3000000003fffd7f6feff214f330000000007ffd7fedfef210f30000000000ffd7fefbff213f300000000007dd7fefdff113f32300000000000057fefff5111f000000002992d294c979112f43333332000000001bded7bd6f7b112f3000000000fffd7ffbbff114f34350000000007efd7ffdb80213f3320000000007ffd7fbdfef210f344130000000005fbd7eedfbf212f320000000001ffd7ffd6ff214f330000000001ced7b8c77b112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r27_22 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,27),(2,29)] 0 22 33
      0x3000001defffed7000000314f433332000001fefffec7fffbf8314f33331000000000000d7ffbff0211f000001cf7bdec7bdef70112f333000001fedfff57ff0000113f44354000001fefff757ffbfc0113f4333343333100000000000057ffbff8211f000001ef5ad257ad6978112f1000000ffefff90000000214f000000ffffff97fffffe116f1000000ffefffc0000000214f000000ffffffc7ffffff116f1000000fbbfffd3e00000214f3000000fbffffd3ffffef110f2430000003bffffd6ffffef110f0000000fffffd7000000310f3333333300000000001fd77ffe7f214f1000000000000d77ffbfb213f0000000f7bded73def7b112f11100000006fdfbd7800000212f40000000fbfffd7be0000214f43430000000002040000800800000000ffdfbd3bf7ff7124f3300000007bfffd79ffeff214f33300000000003fd7bffef7114f2211100000000000057afdfbd212f000000073bdcd39dee79112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r27_33 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,27),(2,29)] 0 33 38
      0x3000001fbffdfd7ffff00110f34334343333000001ef7bccd7bdee00112f43000001affff7d7800000114f334000001fffef7d7ffe800110f3443344000000001ef7d7ff3fc0211f330000016f7ad697bd6f40112f3000000ffbffbd0000000215f000000fffffbd7ffffe0116f10000017feffdd4000000213f000001effffdd7800000114f433332000001fdfffd97fff7f0014f333330000016f7bdc97bdef50112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r27_38 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,27),(2,29)] 0 38 42
      0x3332000001effdbfd7fff000310f433333000001ef799ed7bdc000112f2332000001ffbe7fd7fff800214f344333000001ef7a5ed7bda800112f4233000000fbff7fd7a00000113f3000001fdff7fd7e00000114f23000001fedf7fd7ff0000314f3434340000007fbf7fd5ffec00313f33333000001695b5e94adec00112f30000007fffbfd0000000113f222333000001efdfbf56800000112f32233000001ff3fbfd7fc0000313f3000001febfbfd7fe0000314f3000001ffdfbfd7f70000114f444443000001ffff3fd7f7fc00114f2000001efff9fd7fffe00310f340000017fffafd7fdfe00014f344354000001ffefbf57fffa00213f3000001efffbf97fffe00310f33333343200000002ffbfd7effa00314f3333333433320 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r27_42 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,27),(2,29)] 0 42 49
      0x3000000febfffd0000000215f000000feffffd7f80000116f333434000001ef7bced7bc0000112f3000000ffbfffd7fe0000116f000001efdfffd7800000310f332000001fedeffd7ff0000314f3433000001ef5aded7bd0000112f23000001fdefffd5f00000114f433000000ffef7fd7ff8000215f33344000001ed6b5ed6bd8000112f25000001fef7ffd7e80000110f3330000017ef5fbd7efc000113f35000001febbffd7f80000313f33350000001febffd77fe000213f34000001ee7bded73de000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r27_49 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,27),(2,29)] 0 49 56
      0x40000017bffffd4000000110f1000000bfefffd0000000214f000000bfffffd6000000116f1000001cffeffd7000000211f4344320000019ffff7d7000000014f34000001cb6bd6d5000000112f4334000001effffdd7800000014f34000001cf7bdcc7800000112f000001e7ffffd7800000310f1000001f3ffff57c00000014f32000001f7fbffd7400000014f2000001f7beffd7c00000313f444100000057feffd5c00000211f3000001e37aded5800000112f000001ebffffd7800000110f33433000001eb7bded7a00000112f1000000fdff7fd0000000013f10000017dfbffd4000000010f210000013dfbffd6000000310f3000001dcffffd7000000314f1000001edbfffd7800000313f15000001f9bfffd7e00000313f114412000001fdf7ffd6f00000014f1114111111000001fdfffed7f00000013f1000001fdefff57f00000010f2000001fcffff97f00000314f14410000003dfbffd6f00000310f44500000004ffffd7d00000314f00000000210842000000300000001def795e00000021f00 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r27_56 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,27),(2,29)] 0 56 59
      0x000000ffffffd0000000116f = true := by decide +kernel

private theorem seed27 : checkOwnerSeed 30 27 = true := by
  have h : Free.Cover 30 ([(3,27),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r27_0) (Cheap.HC.of r27_13)) (Cheap.HC.app (Cheap.HC.of r27_22) (Cheap.HC.of r27_33))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r27_38) (Cheap.HC.of r27_42)) (Cheap.HC.app (Cheap.HC.of r27_49) (Cheap.HC.of r27_56)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r28_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,28),(2,29)] 0 0 15
      0x34332000000000fffcfefbdff214f33330000000007bdcf6b9ef7112f33333420000000005ffcfff5ffb211f330000000006bdcf7b5ef7112f000000000007cfffefdf313f0000000003ffcfffefdf110f233333330000000000bdcf7bdaf7112f2243300000000001fcdffff3f014f3100000000001fcfdff77f213f1300000000001fcffffb7f014f33110000000000000fdfbf7e212f000000000015cd5bda76112f400000000000dcfffffb0310f100000000000fc7fffebf014f00000000000fcdffffbf014f100000000000fcefffbbf314f3200000000000fcfefffbd014f200000000000fcff7fdbf214f3300000000000fcffff7bf213f00000000000fcffffbbf014f200000000000fc7fffebf014f1000000000003cffff7af213f1000000000001cf7fffb7113f3000000000000cdffffbb114f10000000000000ffffdbe214f000000000005c463d2a2112f000000000007cfffffdf110f333333000000000001cf7fffe7114f000000000001cf7bdee7112f21000000000000cffffdfb115f210000000000000ffff7fe114f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r28_15 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,28),(2,29)] 0 15 22
      0x300000007dfffcfdf0000213f33300000002040000004080300000005fbf7cfdfbf40222f3353000000037fffcfcffdff214f330000000001ffcfdff7ff213f31330000000000f7cfdfbb7e212f3300000006d7a5cf4bd2f7112f3333400000003ffffcf6fffdf210f33100000000003fcfeffcff214f1000000000001cfeff7f7213f00000002f7bdcf6bdef7112f2300000000ffffcffbffdf110f450000000073ffcffcc000311f33343000000007ffdcffdfbf0314f3000000007ffecffdfbf8314f3000000007fffc7fdfdff214f3000000007fffcdfdfdff214f3000000007fffcefdfdff214f352000000005fffcfbdf7ff213f33000000003fffcffcfdff214f42000000001dffcffd7ffb211f310000000000ffcffdf3ff213f2300000000000fcffdff7f114f23000000000000cffdfffa113f30000000000000ffdffee111f0000000074b4c4385a72112f4333000000003ffbcffefde0214f333000000003fffcfbeffdf210f33000000003fffcffcfdff214f33000000000077cffefdff114f330000000033b9cf38dcf7112f33434000000001dfecfff7ff8211f4000000001fffcf7f77ff213f33430000000001ffcfff6ffb211f3300000000001fcfff7f7b111f300000000179ccf7b4e77112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r28_22 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,28),(2,29)] 0 22 31
      0x23000003fb7fff8fe00000214f2000001ffbfff8ffe0000215f3122000001fffffd8ffffff0215f3333333000001fb8efd877ee3be114f233333332000000007fffcbfbfdff214f333000000def7bdcb7bdef7112f2350000003edfffcef80000213f3420000003f7f7fcefffc00214f3200000037ffdfceffff00210f3332000000007fffcefdffdf210f3000000000fffceffbdff214f330000000003ffceffedff214f330000001ef31dce798ef7112f43333230000001f7fffcd7ffdff214f33330000000000000f7ffffe110f0000001af7bdcd7bdef6112f3343333330000000ef7bdcf3bdef7112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r28_31 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,28),(2,29)] 0 31 37
      0x2233333000002fdfbe7cfdfbf00113f1000003d7fff7cf000000210f335000003efbff7cffa0000113f3343200000007fff7cfdfff80310f333000003deb7b5cf5bdec0112f000001fffffbc0000000110f2000001fbfffbcfe00000110f2000003dfbffbcffe0000114f3225000001fffefbcffff000110f2000001fffff9cfffffe0215f3333333000001fb8ef9c77ee3a0114f11000000000005cffeffd0310f000003f7fffdcfffffd0110f333000003f77ffecffc0000114f44333320000000ffdfecfbf7ff8211f34333000003de73bccf39def0112f3332000001fffbff4fffe000215f43333333000003def3bd4f79def4112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r28_37 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,28),(2,29)] 0 37 40
      0x3000001efff7fc0000000111f22222235000002fbff7fcfa00000114f222235000002ffdf7fcfbf0000114f22244000003effb7fcbffc000111f22000000102000810204001000003efdf3f4efdf800023f3000003efff5fcffffc00310f5000003ffff6fcffefc00110f2250000037ffb77cffefc00311f142000000421004010840000000003bdef7b4ef7bc00122f2000000210842008420003000001def73dc77bdc00222f5000000ffff7fcbbffc00114f50000007fff7fcdbffc00114f40000000108420004200010000001ef73dcf7bdc00222f4224445000000003b7fcffefc00311f44444450324333333000003ded7bdcf6bde00112f333000003fe7fdfcffc0000314f43333350000000007dfcfffd700213f3000003de779dcf3bde00112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r28_40 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,28),(2,29)] 0 40 47
      0x23000001fbbfffcfe00000215f3113000003efbffdcffe0000014f33000001fb8efdc77e0000114f000001ffdfffc0000000214f000001ffdfffcfff0000116f3000003bfefffcc000000114f43000001fdefffcff00000215f33333340000039ce7bdce7b8000112f4000003f7f7ffcfffc000110f4000003f7fbffcfffe000110f3000001bffdffc0000000111f344433334000003f7fdfecfffd000014f430000003f7dffcefff000214f343000001ccf5bcc67bd000112f244000003affcffcf800000211f3000003ff7effcffc0000214f4341111120000004080020408100030000013e7cf9c3e7c800122f330000000f7effcfbff800214f43000003ce76bdc73bd800112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r28_47 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,28),(2,29)] 0 47 52
      0x3000003d7fffecf000000114f42000003f7efffcdc00000014f31343000003d6e73dcf400000112f3000001faffffc0000000314f30000037bffff4c000000114f1000003bbffdfce000000111f3000003dbffff4f000000114f441000003fb3fffcfe00000214f5000003fb9fffcfe00000313f32000003ebfbffcfe00000310f2000003fbdeffcfe00000213f2000003fb7f7fcfe00000214f3000001fbffbfcfe00000014f2000003fb7fdfcfe00000214f443000003dbfffbcfe00000014f31000003fafffecfe00000314f5000003fbdfff8fe00000213f3330000011892008e400000112f21000003ddffefcf000000111f334343000002dcf7bd4f700000112f344333000003def3bdcf780000112f4000003fb7fffcfe00000214f332000003ff3effcffc0000313f33333000003da76bdcd780000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r28_52 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,28),(2,29)] 0 52 59
      0x2000001fdffff80000000014f1111111111000000fff7ff80000000011f000001fc51fe00000000114f333134000002def6bdc8000000112f40000036fffffcc000000310f313330000034ef7bdc4000000112f334330000039ef7bdce000000112f3343000003def7bdcf000000112f343333000003cef7bdcf000000112f = true := by decide +kernel

private theorem seed28 : checkOwnerSeed 30 28 = true := by
  have h : Free.Cover 30 ([(3,28),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r28_0) (Cheap.HC.of r28_15)) (Cheap.HC.app (Cheap.HC.of r28_22) (Cheap.HC.of r28_31))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r28_37) (Cheap.HC.of r28_40)) (Cheap.HC.app (Cheap.HC.of r28_47) (Cheap.HC.of r28_52)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r30_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,30),(2,29)] 0 0 8
      0x300000000001f9fffdf7e114f3100000000000f9dffefbe313f300000000000f9effff9e014f43400000000000f9ffffbbe014f40000000000079ccf7b9e112f20000000000079fbfffd6014f30000000000079ffffbde014f0000000000020200810020000000000059daf7ade122f341220000000000039f7efdea012f1430000000000039dee7bce112f4120000000000019fddffe6211f32120000000000019bf7efd6012f32120000000000018fdfbf76012f430000000000019dc73bd6112f20000000000009ffff7fa115f400000000000017fff7fc214f10000000000001bffdffc011f1111100000000000013fcd9fc114f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r30_8 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,30),(2,29)] 0 8 13
      0x43343320000000002f79def6bde112f4330000000001ff8ffff7fe214f443330000000001ff9fffd3fe314f4320000000000b78daf53d6112f334330000000000f79def7bde112f34200000000007f9fbffdf6014f34330000000000779daf79de112f400000000001f9ffefe00311f4240000000000080210842030000000000359def7ad0222f0000000000080210842010000000000369def7ad8222f100000000003f1dfffefc114f1200000000001f97fffefe115f200000000003f1bfffefe110f421200000000001f9fbffefe115f21100000000000210802008300000000003d8f7bdef6122f1122200000000003f97ffbefc011f200000000003f9fffcefe314f1100000000003f9dfff6fe114f1100000000003f9dfffcfe114f2422220000000000001ffffefc015f50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r30_13 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,30),(2,29)] 0 13 21
      0x3200000001ffff9feff7fe115f3333333333332500000001f7ef9ff5ff80211f333300000001fffe9ff7ffb8310f300000001ffff1ff7f7fc214f43300000001ffff9bf7ffbe310f300000001ffff9df7f7fe214f4300000000ffff9ef7fbfe314f300000001ffff9f77f7fe214f300000001ffff9fb7f7fe214f4200000001ffff9fe7ffbe310f43000000007fff9ff5f7fe214f3000000003fff9ff6effe313f443430000000001bf9ff7f7fe114f332300000000001f9ff7fb7e314f24223220300000000ffff9ffbfffc116f3000000007fff9ffdfffc116f30000000000001ffefff4111f000000003fff9ffefffc116f330000000000001ffd7fec211f000000001fff9fff7ffc116f3000000000fff9fff9ffe114f343343340000000006b79def5bde112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r30_21 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,30),(2,29)] 0 21 27
      0x3000000ffffff9bfffffc116f111220000000000001def6bdc212f0000007fffff9dfffffc116f3333343340000003bdef79cef7bde112f333333433440000001bdef69d6f7b5e112f33343330000000fffff9bbffffc215f435200000001ff7f9fb7ffde113f3430000000000001fbffffc215f00000003cef799a77bdc112f3335500000007bf7f9fdfec00313f32300000005fffb9fdff7e0214f5300000007bfff9bdfeffe313f343533000000000fff1fdf8ffe213f44310000000000001fdffefc111f00000003de7399cf39dc112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r30_27 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,30),(2,29)] 0 27 39
      0x233000006fff7bf9ffdfe00111f2000004010842100000002000003def7ad8f000000021f3000007dfffef9fffff00110f33000007ff7ff79fffdfc0114f231000007bbfffd9e000000113f3000007fdfffd9ff00000214f3333320000003dfffd9efff7f0214f333310000000000019fffff60210f00000739def59cef7bc0112f14000007dffefe97000000010f3000007dffffe9fffff78110f332000007ddffff1ff00000210f32000007fdefff1fff8000214f33343200000001ffff1ff7ff7c210f33300000779cef71ce77bdc112f33333334340000037bdef78def7bde112f1000000fff7ff90000000211f31000001bf7fff96000000213f3333455000001ff7fff17ffdffc213f434313200000000007f97bff9f6314f500000000000f97fffbbe113f3100000000000397fff7ee214f0000003bdef315ef798e112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r30_39 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,30),(2,29)] 0 39 52
      0x2332000007f9feff9fe00000214f330000077bdef79de00000112f000007fdffff9ff00000115f000004000842100000002000003def7bd8f000000021f000007deffff9ff80000110f2130000076f7ffd8c000000114f000007df7fff9f000000113f3333000003ff7fff8ffc0000213f330000075b5ef78dec0000112f33333000007fdbff79ffe0000214f50000007f3fff9dfe0000213f00000007bfff9fde0000313f30000077b9ef79dce0000112f3000007ff5fff9fff0000114f3000007ff6fff9fff8000114f22223000007edfdff9f800000214f1000007f5fdff9fc00000214f35000007fdfdff9fb00000114f000004081020008100001000003f7cddf9f7e0000222f3000007fdf5ff9fffc000214f2000007dff9ff9fffe000210f3245000006fff5df9ffdf000211f34000007bffdf79ffef000014f3000007dffdfb9ffff000210f3000001fdfdff97fff000214f3000000fefdff9bfff000314f330000003efdff9efff000314f3334400000721d0d390e96000112f223335000007ff7edf9fffd800213f343340000000002ff9fffe800313f0000076bded795ef6800112f23000003bfff7f9e000000114f23332000007dfff7b9ffffc00210f33330000073bde739def7800112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r30_52 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,30),(2,29)] 0 52 59
      0x111000003ff7fdf80000000213f000003f7efdf80000000113f33333000001ffff7f90000000014f31000005fdfffb90000000214f0000057bde7390000000112f1000006fff7ff98000000111f3320000077f77ff9c000000213f110000077dfff79c000000214f0000077bd6f79c000000112f31000006bff7ff9e000000111f33332000007ddffef9f000000214f330000075bdee79d000000112f1000006eff7ff98000000211f10000076f7fff9c000000213f000007afffff9e000000110f1000007e7fffe9f800000014f1000007e9ffff9f800000214f000007ef7fff9f800000213f1000007edbfff9f800000214f312000007ef7fbf9f800000213f1000003efffdf9f800000315f3000007affff79f800000014f1000007edffff1f800000214f1000001edffff97800000214f000000efffff9b800000310f3000006231e9711800000112f = true := by decide +kernel

private theorem seed30 : checkOwnerSeed 30 30 = true := by
  have h : Free.Cover 30 ([(3,30),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r30_0) (Cheap.HC.app (Cheap.HC.of r30_8) (Cheap.HC.of r30_13))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r30_21) (Cheap.HC.of r30_27)) (Cheap.HC.app (Cheap.HC.of r30_39) (Cheap.HC.of r30_52)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r31_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,31),(2,29)] 0 0 9
      0x4100000000003f4fffeefc214f33344300000000000357fffeec114f0000000000015ffffef4110f00000000002f4bdef6a4112f10000000000005fffbf78214f00000000001f5fffff78116f100000000000f4fffefbc214f333410000000000015f7fffb4113f00000000000f4bdef7b4112f10000000000005fffefd8215f0000000000075fffffd8116f10000000000035bffff6c014f444310000000000035fffbfac213f0000000000035bdeb7ac112f10000000000005fffbff0214f0000000000015ffffff0116f330000000000005feffff8215f4410000000000005bffff78014f30000000000005bcef738112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r31_9 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,31),(2,29)] 0 9 15
      0x000000000fff5fffbffc114f4500000000077f5fff9c00213f43420000000007ff5f7fcffc313f340000000007ff5fff9ffc213f4300000000056f5a5e97bc112f440000000003ff1fffeffc214f34344320000000001ef1b9ee79c112f20000000001ff5fffe7fc115f33420000000000ff5feffafc210f4330000000000ef5bcef3bc112f3410000000000775ffefdc0311f100000000007b5fffbde0213f100000000007d5fffedf0214f500000000007f1fffedfc313f00000000007f4ffffdfc014f200000000007f5f7ffdec014f200000000007f5fdff9fc314f200000000007f5ff7f9fc314f200000000007f5ffbfddc211f200000000007f5ffdfdf8215f20000000000775ffefdfc014f100000000007f5fff6dfc214f00000000007f5fffedfc313f200000000007f5ffff5bc310f00000000007f5ffff9fc314f200000000003f5ffffcbc310f10000000000075fffeddc313f10000000000015fffedf4313f000000000001041000c020000000000400b406014122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r31_15 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,31),(2,29)] 0 15 21
      0x433333333334300000003fff75fefff80310f400000003fffb5feffee0210f344300000003efff5defffbc014f5300000003f7ff5eefffdc014f200000003ffff5f6fffbc310f4300000003bfff5fcfeffc313f5300000001ffdf5fe7fff4113f300000000ffff5febeffc214f40000000077ff5fedfffc110f50000000037ff5feefffc110f5000000001fff5fef3ffc213f4220000000000ff5feffbfc314f400000000000408002040300000000003b57efdebc122f2000000008081584040bc112f300000001ffff5ff7fff8116f300000000ffff5ffbfefc110f344343000000005fff5bfdff7c014f33444000000003de75bdcf3bc112f34443000000002fff5dfeffbc014f332000000003def59def7bc112f43433000000001fff5f7f7ff8215f443300000000007b5fff7dfc114f3000000001deb5b5e75bc112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r31_21 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,31),(2,29)] 0 21 28
      0x3000001ffffff57fffff8116f3333344200000003f7ff5beffdfc113f433000000f79def5bcef7bc112f10000003bffff5c000000214f33343230000007efffd5dffbff0213f4433000000000fff5dffbbfc314f300000000003f5dfffefc113f310000000000035dffefec214f00000037bd6d59deb6ac112f33333334330000000017ff5eff7fdc114f4300000037bcef5ade77bc112f10000000000005f7fbff8214f0000001fffff5f7ffff8116f3333344433300000000000f5fbfffb4114f30000000000035fbfffcc113f00000007adef5b96f7ac112f10000000000005fdfbff8214f00000007ffff5fdffff8116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r31_28 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,31),(2,29)] 0 28 37
      0x214000007bffff75ffffec0110f333333333100000000000b5fffbfa0213f000006f7bdeb5bdef7a0112f3000006fbfffd58000000214f331000007bfeffd5fff8000210f33000000102040010204001000007efdfb95efdfbe0222f33433100000000007d5fffedf0214f00000000000d5fffffb0310f000006f7ade95bd6f5b0112f33000007f3fffe5fc00000214f3333333100000000000e5fffbfb8213f000006f7bdee5bdef7b8112f3333333320000003fffff1efffefc210f33444000006f5bdeb1adef5bc112f333333333200000001ffff4ff7ffdc110f3444000002f7adeb4bd6f5bc112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r31_37 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,31),(2,29)] 0 37 49
      0x233000007febfff5ff80000213f333000007fafffd5ff80000214f33000002f6bded5bd80000112f23000000084210042000000000006f72def5bdc0000221f3000005ff6fff5ff80000111f2223000007bff7df5e000000013f000007bff7ff5fffc000110f230000077bfbff5c000000214f23000000400008008000002000007bbfbf75f600000124f000007fefbff5ff80000213f33000007fbdbff5fff0000214f4000007fff9ff5fbfe000014f3000007bffb7f5fffe000210f34000005fffbbf5ff7e000014f33000007fbfbff1fffe000214f3000003fbfbff4fffe000214f30000001020000040000020000006fdbff5dbfe000320f30000001bfbff5f7fe000214f33344400000652992f094c8000112f33000007fefdff5fffb000114f333333343000006f7bcef5bdef000112f2333000007fb7fbf5ffc0000214f33000007fbdfbf5fff0000214f2000007bffbbf5fffe000210f333334333000006f719af5b8cf600112f000006ffffdf58000000114f000007bfffdf5e000000210f333000007fbefdf5fff8000214f3334443000006b7adcf5bd6f700112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r31_49 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,31),(2,29)] 0 49 59
      0x333320000037fffef40000000014f000002f7bdef40000000112f21000006feffff58000000114f232000007bfefff5c000000014f000005bfefff5e000000111f1000005dfefff50000000211f111000006cfdfbf58000000212f40000071fffff5c000000210f0000079fffff5e000000210f3000007dbffff5f000000214f1000007daffff5f000000214f322000005dfcfff5f000000211f2000007deefff5f000000213f12000003dfff7f5f000000014f2000007dbffef5f000000214f1000007dbfffe5f000000214f40000079fffff1f000000210f350000005effff5d000000213f000004128d6e19000000112f33000007ebffff5f800000214f32000007ebfbff5f800000214f34000007afffdf5f800000210f330000006fffff5d800000310f000006e3b9cf59800000112f321000005f3efff5fc00000211f31000007f3dfff5fc00000214f3334000006f39def59c00000112f3332000007fafbff5fe00000213f3333000006f3b9ef5bc00000112f2000007bdffff5e000000210f3332000007bdff7f5ff00000210f333000006b5bd6f5bd00000112f = true := by decide +kernel

private theorem seed31 : checkOwnerSeed 30 31 = true := by
  have h : Free.Cover 30 ([(3,31),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r31_0) (Cheap.HC.app (Cheap.HC.of r31_9) (Cheap.HC.of r31_15))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r31_21) (Cheap.HC.of r31_28)) (Cheap.HC.app (Cheap.HC.of r31_37) (Cheap.HC.of r31_49)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r32_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,32),(2,29)] 0 0 10
      0x100000000007edfff7df8114f4344200000000003edfefdef8214f43300000000001ed6adee78112f500000000000edfffef00313f33400000000001edfffdf78214f3100000000001edffff378314f00000000000ed7bdc778112f11111100000000000edffffdb8210f1000000000002dff7ffa8211f000000000006dbdb6da8114f1000000000004dfffdfd0214f1000000000002108021082000000000004cf7bded0022f11110000000000045ffa2fd8114f33344000000000002d7bdef68112f11000000000000100421003000000000000cf7bdef0022f1111000000000000dfefff70011f1000000000000d66f7b30114f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r32_10 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,32),(2,29)] 0 10 17
      0x3000000003ffedffe7ff8114f44343344000000001bded3bd6f78112f3000000000ffedfffbff0116f40000000007bedfffde00214f4320000000007fedbffdbf8314f3444300000000039ed39dcf78112f4334200000000001edfffef38310f0000000003ded7bdef78112f4343343400000000019ed7bdc778112f4350000000000fadfffebe0313f320000000000fe5ffffbb8310f20000000000fed7fffbb8310f20000000000feddffdbf8214f20000000000fedf7ffbe8014f30000000000fedfbffbf0014f420000000000fedffbebf8313f0000000000fedffdfbf8314f0000000000fedfff7bf8213f0000000000fedfffdbf8314f00000000007edffff9f8314f500000000003edffff8f8210f00000000000edffffbb8114f5000000000002d7fffbe8113f000000000020440010a0200000000009011314808122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r32_17 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,32),(2,29)] 0 17 24
      0x3343330000001ffff6df7ffdc0210f33200000001fffedf77ffb8310f42223000000000002df7fdfe8214f0000000f6bd6d735eb68112f3200000007fffedfbfdff8115f400000005fffedfd00000214f45000000073ffedfdc0000314f444444442500000007bfbedfdfee00314f4500000007fbdedfdeff00311f4300000007fff6dfdfff80015f2300000007bffadfdfefe0314f2100000000421084010840000000007bdee1bdef7b8122f2300000007bffecfdfeff8314f21300000007fffedddfffb8310f2500000007effedf5ffff8110f500000007effedf9ffff8110f442000000037ffadfcffef8111f5200000001bffedfd7eff8314f500000000effedfdbfff8110f452000000003fbedfdeffe8114f42000000001ffadfdf7ef8111f222420000000001bedfdff7e8114f2300000000007edfdfedf8314f222222501000000000000dfef7ff0214f00000003fffedfeffff0116f200000001fffedff7fff0116f330000000000005ffbffd0111f00000000fffedffbfff0116f3330000000000005efdfbf0113f000000007ffedffdfff0116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r32_24 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,32),(2,29)] 0 24 34
      0x40000057ffffcd0000000210f3000000204080020000001000007ddbf7cddf00000222f33333000007f7fff8dfffdfe0214f340000003ffffcdefffdf0210f33344000005ed7bd8d6bded70112f33000007fdfffe5ff00000213f3320000077ffefe5ffff800210f000002101000040420003000005efef7e5bfbdc00121f343200000037fffe5effdff8214f433000000001ffe5fff6ff8114f000000000010000210003000000000fee5ffdaff8124f3100000000001e5fffbf78113f000005ed7a5e56bd2f78112f3000007fffffe9ffffff0116f1000000000000cfff7ff0214f000003fffffecffffff0116f1000000000000d7ff7ff0214f000001fffffed7fffff0116f3000000fffffedbfffff0116f3333343200000000fffeddfbfff0215f2220000006f73ded5b9ef78112f333334334420000000000fedefffbd8114f300000000007edeff7df8213f30000002f7bd2d6bde978112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r32_34 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,32),(2,29)] 0 34 48
      0x3000007fd7ffedffc0000114f3000007fdbffedffe0000114f223000003ffd7fec0000000211f2331000005bbf7eede000000112f3000007dff7fede000000114f2000007fdf7fedff00000213f5000007fef7fedbf80000113f4000007ff77fedfec0000110f33000007f7f5fedfffc000214f3000007f7f77edfffc000214f30000077ff7dedfffc000210f3000007f7f7f6dfffc000214f35000007fdf7fcdfff4000213f43000001f7f7fed7ffc000214f40000003fb7fedeffc000313f334440000018c7154c63c8000112f234000007ffebfedff78000110f32000006fffbdedffbe000014f14400000003dbfedfe7e000211f3000007bdebded7ef6000114f23000003bffdfede000000113f23320000077ffd7edffff000210f333444000005af795ed7bda000112f333000003ffdefedff7f800111f20000000421084000000020000077bdeb69c000000021f30000077fffbedffffc00110f33000007fdffdedfff7f00114f210000057ffff6d0000000210f3000007fdfff6dff00000213f3320000077fff76dffffc00210f33433431000000000016dfffdf40214f000005ed7b56d6bdaf40112f0000004210800000000020000073def7adc000000321f30000077ffffadffffde0110f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r32_48 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,32),(2,29)] 0 48 59
      0x3000003ffdffec0000000111f33313000005ef79ded0000000112f33000002ffdffed8000000111f3331220000037fdefedc000000211f330000056f7aded4000000112f13000003bf7ff6c0000000114f1000005bdfffed0000000213f100000797fffede000000214f3000007b7fffede000000014f1000007bbfffe5e000000014f2000007bf7ffece000000014f2000007b7dffede000000214f320000073fff7ede000000210f2000007b7ffbede000000214f20000073fffdede000000210f21000003bfdff6de000000211f115000007bf7ff4ce000000114f41000001bfdffed6000000211f440000003fdffedc000000211f000001835b14c0000000112f23000005effffcd0000000114f3333000005ef7bded7800000112f000007f7fffedfc00000115f10000077bfffedfe00000110f233000007fdbffedff00000213f33343000005ed3bded7900000112f33000000204080020000000000007de3f7eddf80000222f24000003fedffedff00000211f33333000005ee5bded7a80000112f = true := by decide +kernel

private theorem seed32 : checkOwnerSeed 30 32 = true := by
  have h : Free.Cover 30 ([(3,32),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r32_0) (Cheap.HC.app (Cheap.HC.of r32_10) (Cheap.HC.of r32_17))) (Cheap.HC.app (Cheap.HC.of r32_24) (Cheap.HC.app (Cheap.HC.of r32_34) (Cheap.HC.of r32_48)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r33_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,33),(2,29)] 0 0 11
      0x2000000000000108421001000000000001c77bdae0222f0000000000fddffffbe0116f1000000000001dffefde0214f00000000007ddffffde0116f1100000000002108420080100000000001cd7bdee70022f1000000000005d7fffed0114f00000000003ddbf7eed0113f300000000001ddffffb70110f4400000000000ddbffffb0310f31431200000000000ddfeff730211f3400000000000d8b7b5690112f342000000000005df7fffc0014f4134000000000005cd7aded0112f000000000000010842000000000000000def7bde0321f11114111111000000000001dfbffde0010f14400000000000014cd7820110f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r33_11 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,33),(2,29)] 0 11 16
      0x50000000017fddfef4000211f4333000000001ffcdfff7bf0314f343430000000003fddfff6fe0215f43300000000001dcfff7f70111f5000000000000dfff7fe0113f000000001798cf7b4c60112f445000000000fbddfffae00313f3000000000ffdcfffbdf0014f000000000ffddeffbff0214f43000000000ffddffdbff0214f50000000007fddfff8ff0313f40000000003bdce799ef0112f14000000000001dfefdf60211f0000000007fddfffdfe0116f450000000003f5dffeefc0213f0000000003fd5fffeff0014f43340000000000fddfffebf0113f100000000003dddffeef0111f00000000000ddfffefb0310f0000000003b54f7bcab0112f4100000000017ddfbff400013f40000000001bddfffe600313f10000000001dddffef700310f450000000001f5dfffe7c0313f50000000001f9dffff3e0314f20000000001fcdffef7f0310f0000000000100421004030000000001ed5bdef7b0021f1120000000001fdd7fff6f0014f120000000001fdddfff7b0014f11120000000001fddfdef7f0310f50000000001dddfeff7f0013f150000000001f5dffbf7f0013f40000000001fddffef7f0010f10000000001fdcfff77f0010f1411100000000007ddffef5f0310f1100000000001ddfffe770313f44000000000001dffff7e0015f00 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r33_16 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,33),(2,29)] 0 16 22
      0x433500000007fbfddfdee000311f44500000003ffdddfdeff00213f35300000007f7fddedfffd0014f43122000000007fbddfdd7fb0310f450000000003fddfdeeff0213f33000000000001dfdffee0111f00000004f39dce59cee0112f3333333343400000003fdfddfaffff0014f500000001ffdddfe7fff0113f44220000000063bdce21def0112f33344300000001fffddbf7ffb0310f3443200000000f6bdcb735ef0112f34300000000fff5dffbbfc0214f43340000000000fddffbfbf0314f300000000001ddffbfef0114f200000000f7b54f7bdab0112f33133000000000000d7bdef60112f000000007ffddffdffe0116f44333000000003ffcdffedff0014f34344300000000007ddffefdf0113f43000000000015dffeff70114f0000000033b8ce78dc70112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r33_22 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,33),(2,29)] 0 22 26
      0x3333342220000005ef7bdcd7bdef0112f0000003bfffddee00000213f3450000003bdffddefe0000213f250000003bf7fddefec000213f250000003bffdddefeff00213f0000002108401084210000000001ef7bcce7bdef0221f0000000210840008421020000003def799ef7bde0121f300000003fffddeefbff0214f2220000000001fddefff770113f00000000001ddeffff70113f220000003b97dc9ee5f720111f333344342300000000003ddf7ffee0114f40000001ef7ad8f7bd6d0112f44440000000efbfddfb80000311f440000000fbbfddfbe0000311f44450000000ff3fddfbec000311f50000000ffbfddfbee000311f24442430000000ffff5dfbfff80310f230000000fbff9dfbfefe0314f4230000000fff7d5fbfffd0114f230000000fbffd9fbfeff0314f530000000fdffdcfbff7f0014f430000000ffefdd7bfbff0011f11520000000fff7ddebfffd0114f0000000084210802108030000000f7bdcd73def70122f225300000001ff7ddfb7ffd0114f2000000000421080010803000000007bdcd7bdef70122f2222230000000001fddfbfe7f0314f330000000000f5dfbff9f0111f22222250 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r33_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,33),(2,29)] 0 26 31
      0x31000006fdfffd98000000114f34000007fbbffd9fe00000211f332000007fdfdfd9ffff000114f3000001000800000200002000006fff7f59ffdffc0121f33000007fdfffd1ffff7f0114f4320000007efffd9dfffbf0314f343000000003ffd9ffef7f0114f320000000000fd9ffffb70110f3100000000000d9fffdfb0113f000002daf5b50d7adab0112f32000003efdffdcfff0000214f33200000003fffdcfefffd0110f30000000007fdcfffddf0114f500000000003dcfffeef0313f000000204800002400002000003de97bdcf4bdef0122f33000001fefffdd7f80000314f333323000001f7fffcd7ffdff0014f33443200000000007dd7fffde0110f4100000000001dd7fffb70210f000001cef738c77b9c70112f334000000fbbffddbfe0000213f43443000000ffbffdcbffeff0313f44100000003fffddbdefff0213f4222000000de97bdcb4bdef0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r33_31 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,33),(2,29)] 0 31 38
      0x31000005fbffddd0000000111f3000007efffdddf800000214f3325000007fbff5ddffefc00213f3000000408100040810000000007bf7ed9dbf7ef00222f22000006ffffdcdffffb00210f3433000000000fdddfffbf00214f444000001cef718c77b9c00112f24000007efffeddfffbf80115f3333333333000003def7b5cf7bdec0112f2000005effff9df800000110f3000007effff9dfffbfe0115f31000006ffbffcd8000000211f33000007fafffcdff80000213f4000007ffbffcdfee0000211f2000007efdffcdfff0000214f33000000004000001000801000007ffbff4dfefff40221f22000007fbfffc5fffeff0014f34200000007fffcdfdfbff0214f4300000000fffcdffafff0213f4434000002de97b44f4bdab0112f3333000007fafffd5ff80000114f33333355000001fefffd57ffbff0113f3420000000efffd5fbfbff0113f200000001fffd5ff7ffb0310f4434000003ce673d47339ef0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r33_38 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,33),(2,29)] 0 38 45
      0x2000006ffeffdd8000000210f3000007bfeffddc000000114f25000007fbeffdd7e00000113f3000007fdeffdddf00000114f33000007ff6ffdddfc0000114f4000007ffaffddfee0000211f5000007ffcffdd7ff0000113f000000408100040800001000007bf66fddbf78000222f2000006ffebfddfff8000210f2000007feedfddfff8000314f335000007fbefdddffe8000213f3000007efeff5dfff8000214f3000007efeffd5fff8000214f343434400000007ebfddfde8000311f400000003affddfef8000211f33340000029801954c008000112f224000007effbfddfffa000115f3000006fffdfdd0000000015f000006fffdfddffff000110f3000001fffefdc0000000113f23000005dffefddf000000113f3333000006fffeeddffff800210f3000006fffefd9ffff800210f334440000035ef6ad8f7bd000112f3324000006feff7ddfb80000113f333344000003def73dcf7bdc00112f230000067fffbdd8000000113f23000007faffbddff80000213f4000007ffbfbddfee0000211f3000007efdfbddfff0000214f335000007feffb5dffffa00314f000000194088065032000000007e6bf3559afcc00221f334400000003bfbddfeffe00211f430000000000bddffffa00314f000002de97b54f4bda00112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r33_45 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,33),(2,29)] 0 45 55
      0x1000003bfffddc0000000113f332000006bfbffdde000000210f2000006bfdffdde000000210f1330000039e97bdce000000112f3000007dfbffddf000000111f3000007efbffddf800000111f334000007f6bffddfc00000211f3333000003d6f7bdcf400000112f3333333000003daf7bdcf600000112f22000006fefffdd8000000114f3000007fafffddfe00000314f32000007fefdfddfb80000014f33000007eefff5dff80000214f3000007eefffd5ff80000214f30000007efffdddf80000314f3000002daf5b54d780000112f3130000077f6ffdcc000000114f33000007f77ffdcfc00000114f332000007ef7efddffc0000214f330000077f7feddffc0000014f3000007fd7ffd9ffc0000014f33330000035676ad8b780000112f23134000007efaffdd5800000114f33000007fb3ffddffc0000213f3000007fbaffddffe0000213f33000003ffbf7ddffe0000315f335000001efbffdd7fe0000310f3333000003ce273dc7320000112f23000005efdffdd0000000214f113000007bf5efdda000000212f33332000006ffdfdddfff0000210f3000007efdff9dfff0000214f3000007efdffcdfff0000214f3330000019ed798cf7b0000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r33_55 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,33),(2,29)] 0 55 59
      0x1000003ffbffdc0000000111f1000004fffffdd0000000110f210000037fffbdc0000000113f0000067ffffdd8000000210f10000075bfffddc000000213f0000076ffffddc000000214f10000077dfffd9c000000014f0000077efffddc000000014f20000077f7ffdcc000000014f20000077fbffdd4000000014f10000077edffddc000000314f20000077faffddc000000211f3130000037fff7ddc000000014f30000077fffeddc000000014f10000077fbff5dc000000211f10000077fbffd5c000000211f10000077bfffd9c000000213f310000017fbffdd4000000313f0000024c032504000000112f = true := by decide +kernel

private theorem seed33 : checkOwnerSeed 30 33 = true := by
  have h : Free.Cover 30 ([(3,33),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r33_0) (Cheap.HC.of r33_11)) (Cheap.HC.app (Cheap.HC.of r33_16) (Cheap.HC.of r33_22))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r33_26) (Cheap.HC.of r33_31)) (Cheap.HC.app (Cheap.HC.of r33_38) (Cheap.HC.app (Cheap.HC.of r33_45) (Cheap.HC.of r33_55))))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r34_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,34),(2,29)] 0 0 13
      0x0000000001fbdfffe000314f44250000000003dbdffeef00311f420000000003f9dfffefe0114f210000000003baddffefe0111f0000000003fb5fffefe0114f42111441420000000003dbdfefefe0014f120000000003fbdffaefe0311f4250000000003fadfff6fe0014f0000000003fbdfffafe0114f210000000003bbddffcfe0111f22200000000003bdfffeee0314f22250110000000001f9dfffb7e0014f20000000001dbdffbf7e0014f10000000001fbdffef7e0011f0000000001f1dff8f7e0114f4434300000000007bdef7b9e0112f300000000007bdffffdc0116f313400000000003bdef7bce0112f1000000000003dffff740210f00000000001bdfffff40116f111100000000000bcf7df7a0114f000000000003dfffffc0116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r34_13 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,34),(2,29)] 0 13 22
      0x3000000077ffbdfdc0000211f3444200000007fdfbdf9fffe0014f3442000000056f5bde97ade0112f333300000003fffbcfef7fe0214f333400000001ef7bcee7bde0112f3500000001f7fbdff74000214f500000001ff7bdff5fc00213f3300000000fffbdff37fe0214f3200000001e77bdef3bde0112f44300000000fff3dffb7fc0214f300000000fffb9ffbf7e0014f43422200000000ef739ef3b9c0112f3000000007ffbdffdffc0116f35000000003f7bdffeec00313f43330000000001fbdffef7e0210f4000000002f6bdef6b5e0112f000000000003dfff7fc0215f000000001ffbdfff7fc0116f1000000000003dffdbfc0214f000000000ffbdfffbfc0116f35110000000005bbd7efde00212f50000000007f3dffddfc0213f4420000000007fbdf7fcfe0313f3350000000000fbdfffcbe0313f34000000000731de7798e0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r34_22 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,34),(2,29)] 0 22 27
      0x33334222000000bdef7bdaf7bde0112f1000000000003ddfff7c0210f0000007ffffbddffffc0116f333320000003ffffbdafff7e0210f33200000035ef7bdaf7bde0112f333333333343330000001fff7bdf7f7c00214f30000001fffbbdf7f7e00214f20000000fffdbdf7fff00310f3343430000001fbffb5f7fefe0313f33430000001fbffbd77fefe0313f430000001fdffbdb7fff60014f4445300000007fefbdf5fffa0113f300000003fbfbdf6fffe0114f300000001fffbdf777fe0214f300000000fbfbdf7bffe0114f4423000000000ffbdf7fbbe0314f30000000007fbdf7ddfe0213f24233100000000005b9f7efde0112f2200000000000bdf7fffa0113f22033334443453000000003ffbdfbdefe0313f33400000005eb7adab5bd60112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r34_27 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,34),(2,29)] 0 27 37
      0x23000007f7ffebdffdff80114f33000007f7fff3dffdffc0114f1000000000001dffff7c0210f000007fffff9dfffffc0116f3333333000007dffffa5fff7fe0214f434500000000007adfff7de0113f100000000000adfff7fa0214f000006bdef7a5ef7bda0112f10000000000035ffff7c0210f000007fffffb5fffffc0116f000005fffffb90000000210f32000005fdfffb9ff00000210f000007ff7ffb9ffc0000113f3323000007fdffeb9ffff780114f33000007f7fffa9fffdfe0014f343344500000000001b9fffdf60113f000005bd6f6a9eb7b560112f333333200000007fffbcfdfffc0215f334000003bdaf7bced7bde0112f3000001dffffbd7000000214f3333000001fffefbd7fff000210f3000000100100000200400000001effef9d7fdffa0320f43000001ff7ffbc7fffde0014f32300000000fffbd7fb7fe0214f52000000000ffbd7ff7be0113f2213300000000003bd7efdea0212f0000019de679c6f33ce0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r34_37 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,34),(2,29)] 0 37 53
      0x3000007e7fffbdf800000114f223000005fdfffbdff00000110f3000005fefffbdff80000110f223112000007df7fdbdffc0000214f1133000007367f9b1fcc0000114f345000007ff37fbdfde0000211f4000007ffbbfbdff60000010f1450000007f3ffbddde0000211f4000007f7b3fbd9fc0000114f000005ffdffbd0000000210f1000007b7dffbde000000213f000007dfdffbdf000000214f311300000776ddfbd7c00000212f3000005fbdffbdfe00000210f3000007fedffbdff80000314f3000007dfcffbdfff0000214f3000007dfd7fbdfff0000214f3000007dfddfbdfff0000214f33000007dfdfebdfff0000214f2000005ffdffadfff0000210f3000003dfdffbcfff0000214f0000008102000810000030000007eddfbd3ef0000222f33440000001f5ffbdf5f0000211f33400000590c56ac8720000112f3000005ffeffbdfff8000110f34000007f7f7fbdffdc000114f24000007dffbfbdfff6000115f34000007f7fdfbdffdf000114f23000007f7fefbdffdf800114f34000005ffff7bdffff400110f3000005dfffbbd0000000214f333000000080800060200001000007f7f3bbd9fde000223f335000007dfffbadfff7e00214f331000000007fbbdfddfe00211f34000005bdeb3adef5bc00112f33000007f7ffdbdffdff00114f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r34_53 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,34),(2,29)] 0 53 59
      0x3333000003bdef7bc0000000112f2210000067f7ffbd8000000211f1000006bffff3d8000000014f111111111111000004081000400000002000002f7efdb98000000023f12000004fffff9d8000000210f111000000ff7ffbd0000000211f00000222211110000000114f300000777fffbdc000000114f30000079ffffbde000000115f3000007df7ffbdf000000111f = true := by decide +kernel

private theorem seed34 : checkOwnerSeed 30 34 = true := by
  have h : Free.Cover 30 ([(3,34),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r34_0) (Cheap.HC.app (Cheap.HC.of r34_13) (Cheap.HC.of r34_22))) (Cheap.HC.app (Cheap.HC.of r34_27) (Cheap.HC.app (Cheap.HC.of r34_37) (Cheap.HC.of r34_53)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r35_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,35),(2,29)] 0 0 14
      0x4441000000000777dfbfdc00013f50000000007b7dfffce00313f510000000003d7dffedf00310f430000000007f3dfffdbc0314f30000000007f5dfffdbc0314f30000000007f6dfffdbc0314f41130000000007f7d7ffdec0014f2000000000777dbffdfc0010f11420000000005f7dfbfdfc0014f4140000000007f7dffbdfc0013f40000000007f7dffedfc0014f110000000003f7dfffcfc0313f30000000001f7dfffd3c0314f0000000000f7dfffdbc0314f1000000000077dffeddc0310f45000000000017dfffcf40313f40033322220000000003b75efdebc0012f30000000000008010044020000000002f71cef6b80122f310000000000079ff7f780115f0000000001f7dffff780116f0000000000f75ffffbc0314f3433000000000007dffffb80114f0000000000f71def7b80112f1000000000007dfffed80210f000000000077dffffd80116f432120000000000375efdfac0012f1330000000000379cef7ac0112f1000000000007dfffef00210f000000000017dfffff00116f44313000000000007dfffef80313f000000000007dffffb80310f0000000000078def6b80112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r35_14 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,35),(2,29)] 0 14 23
      0x40000000ffff7dfbfefc0110f334300000007fff6dfdfff80215f343341000000000017dfdbff40213f00000003def69dcf7b40112f344300000003fff7d7efff80215f34300000003def795ef7bc0112f33344343000000003fb7dff6ffc0114f33000000000ff7dff7bbc0314f300000001dc779de63bc0112f00000000fff7dffbffc0114f45000000007df7dff9f000213f43000000007ff3dffd7fc0014f4345000000003ff3dffcffc0113f323000000000077dffdfd80310f000000005cf39dec79c0112f444435000000003bf7df7effc0014f3000000003ff7dffcffc0214f410000000000f7dffafbc0213f000000001af79d6c7bc0112f43434000000001ef79def7bc0112f4434340000000003f7dfffafc0210f3000000000ed79def2bc0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r35_23 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,35),(2,29)] 0 23 30
      0x3333343400000007fff7cfbfffc0110f43000000001ff7cfff7bc0314f30000037b5ef78daf7bc0112f3000000000007d7fffe80115f000001fffff7d7ffff80116f3333333440000003dfff7daffffc0110f322200000079cef798e77bc0112f3000000000007ddfeff80215f0000007ffff7ddffff80116f333333333333330000003ffef7defef800214f30000003fff77defefc00214f350000003fffd7deffef00210f3230000001ffff3deff7fc0014f30000003ffff5defeffc0214f430000003fbff6deffefc0313f4430000003fbff79effefc0313f34430000003fbff7daffefc0313f430000002ffff7dcffff80310f420000000ffff7debfff80310f5300000007fdf7dedfff40113f44000000017ff7def7ffc0110f300000000fff7defaffc0214f330000000037f7defeffc0114f30000000017f7deff7fc0114f24330000000001f7deffef40113f22433000000000017defff6c0111f000000000017deffff40113f220333334220000001bdef79d6f7bc0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r35_30 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,35),(2,29)] 0 30 36
      0x332000007dfdff3dfff0000114f3333432000000000ff3dfffafc0210f440000077bde739def39c0112f33000007e7fff5dfc00000114f3311210000003dfbf5ddf00000014f000007f9bbf5ddf00000313f323000007bfeff5dffe8000214f3332000000effff5dbffbfc0114f443200000001fff5dff7ff80310f4300000771cef598e77bc0112f333000007f7dff6dfff0000114f333343200000001fff6dff7ff80215f32000000000ff6dfffbf80310f40000077bce769de73bc0112f3333333430000077bdef71def7bc0112f333333430000000003f79fffefc0313f30000077bded79def6bc0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r35_36 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,35),(2,29)] 0 36 52
      0x22221000003ff7df7c0000000013f000003ff7ff7dffc0000110f23000006bfbff7d8000000214f3000007bfbff7de000000113f3000007efbff7d7800000114f32000003ff9ff7dffe0000210f2000003ffbbf7dffe0000210f3000007bfbdf7dffe0000214f2000003ffbef7dffe0000210f3000007bfbfd7dffe0000214f320000077fbfe7dffc0000014f3000003ffbff5dffe0000210f3000007bfbff75ffe0000214f3000007bfbff79ffe0000214f43330000022b98c515ec0000112f2332000003ffcff7dfff0000210f333340000077bcef79def0000112f22224000007fefbf7dfb80000211f3335000007bffbd7dffee000214f3000003fffbf5dfffe000210f333340000037adad59d6f6000112f000003fffdf7c0000000015f4000003fffdf7dfffe000110f2000003ffff77c0000000015f3000003ffff77dfffec00110f225000007fffbb7dfff6000110f5000003ffffb7cfffee00210f44000006fdfbb7cfdfbe00113f3332000003ffefd7dfff8000210f333000007bfff57dffefc00214f333400000001ffd7dff7ef00210f4440000077bce579de73b00112f3333333200000002ffe7dfeffb80314f430000077bdee79def7b80112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r35_52 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,35),(2,29)] 0 52 59
      0x23000005bffff7d0000000014f1000005defff7d0000000211f000005effff7d0000000213f32000005fcfff7d0000000211f2000005fedff7d0000000211f120000057ffbf7d0000000011f2000005bffdf7d0000000214f11000005feffd7d0000000211f34000001fefff7c0000000211f00000509c8d780000000112f000002fffff7c0000000210f31000006affff7d8000000214f332000006fef7f7d8000000211f31000006fefff5d8000000211f340000026bd6f590000000112f10000037efff7c0000000211f1120000077fdff7d8000000014f1110000036f99f7cc000000114f231000007bfdff7de000000214f1133000003af99f7cc000000114f1000003dffff7df000000110f0000076ffff7dc000000110f32000007afbff7df800000214f33330000076b9ef79d800000112f = true := by decide +kernel

private theorem seed35 : checkOwnerSeed 30 35 = true := by
  have h : Free.Cover 30 ([(3,35),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r35_0) (Cheap.HC.app (Cheap.HC.of r35_14) (Cheap.HC.of r35_23))) (Cheap.HC.app (Cheap.HC.of r35_30) (Cheap.HC.app (Cheap.HC.of r35_36) (Cheap.HC.of r35_52)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r36_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,36),(2,29)] 0 0 18
      0x3000000007fefdffdff00116f00000000000fdffeff00111f000000003fefdffeff00116f343000000001f6fdfff7800314f55000000001bebdffe7f80311f4335000000001fcfdffb7f80014f33000000000fefdfff3b80314f4400000000156b5bda3580112f55000000000bafdffebe00311f25000000000be7dffebf80311f25000000000beedffebf80311f5000000000fef5fffaf80314f11115000000000befdffebf80311f550000000003efdffe9f80311f0000000003efdfffaf80314f50000000000efdffebb80311f500000000006f5fffbd80114f2000000000fa64bf48900215f444443330000000005af5b5ed780112f344350000000003efdff6ef80213f30000000001ef5bdee780112f100000000000fdff7f700214f0000000001efdffff700116f433340000000000ef5bdef380112f100000000000fdff7fd00214f00000000006fdffffd00116f34443300000000002f5bcef680112f00000000000fdfffff00116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r36_18 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,36),(2,29)] 0 18 25
      0x33350000003ffbefdeffc000210f340000002fffef5effff80310f4430000000ff7efdebfff80114f330000000077efdefdff80114f330000003739ef1a9cf780112f40000000dffefdf000000211f3350000001ffdefdf77f000213f4340000000fffefd77fff80310f4322400000007bdee535ef700112f3344355640000000f7febdb9ffe80011f6140000000017efd9bf7e80012f0000000ffdebdbbf7f80114f3500000001ff6fdfb7ff80113f4400000007adef5b96f780112f333434300000006ffefdedffb80314f3400000005bdef5adef780112f333000000004a0200250100200000003b5ed5bcaf680122f00000000000fdff7ff00114f00000001ffefdff7ff00116f44442200000000fbefddfaff80311f33400000000bdef59daf780112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r36_25 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,36),(2,29)] 0 25 31
      0x33333334433000006f79def1bcef780112f40000027fffefc8000000214f335000003fffdefcfffd000210f3343000000003fefcffefb80314f3000002f7bdef4bdef780112f33333334443000000f7bdcf53dee780112f3333443000000ffbfef9bffef80313f33400000077bdef1bdef780112f40000001fffefdc000000213f3333333333350000007ffbefddfee000311f330000007ffeefddfdf800214f30000007fff6fddfdfc00214f330000007fffcfddfdff00214f440000006fffebddffff80310f430000007fffeeddffdf80210f430000007fbfef5dffef80313f20000007fffef9dffdf80210f33330000003fefefdcffff80114f443300000006ffefdddffb80314f4300000003bfefddefef80313f324442230000000003efddfeef80311f4422300000000000fddfffb00314f20 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r36_31 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,36),(2,29)] 0 31 43
      0x23000007dffbefdff7e000114f4000007fffdefdfffd000110f223000007ff7eefdfdc0000114f334000005fffaefdf7fe000113f333435000000007eefdf7df800211f34000006f738ef5b9cf000112f333333433000006f7bd6f5bdef400112f33000007dfffafdff7fe00114f233000007fdffcfdf7ffb00111f1000000000007dff7ff00214f000007ffffe7dfffff00116f3343000007fdbfebdf7e0000211f3334335000000001febdfff6f80313f3000006f7bceb5bde7780112f33333333444000006f7b9ed5bdcf780112f33330000077bffeedfe00000214f33334340000006fffeeddffff80310f433000000003beedffeff80311f4000006e33dee519ef780112f3333230000077fff6f5ffdfc00214f34443000006f7bd6f5bdeb780112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r36_43 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,36),(2,29)] 0 43 59
      0x31000001fbf7efc0000000213f0000037fffefc0000000214f1000003bffdefc0000000011f3111111000001084000800000000000002f7bdcf40000000222f11000003fdffebc0000000211f100000105fe82c0000000114f3000005dfffefd0000000114f230000077dffefdc000000111f30000079fffefde000000114f22222333000005f9f7efdfb00000113f33320000077efbefdff80000214f322000007fcffcfdf780000211f333000006f6b9cf5bd80000112f30000020408000000000010000057b77efdc000000222f4000007d77fefdfc00000213f30000077b7fefdfe00000214f4000007fd7fefdf700000211f30000077f3fefdffc0000214f342000007fd7febdf7c0000211f3000002040800004000000000005fb77ef9fbc0000222f3333000006713deb18dc0000112f22000007dddfefdff00000213f3000007fddfefdf7f0000111f233000007dff7efdff7c000114f = true := by decide +kernel

private theorem seed36 : checkOwnerSeed 30 36 = true := by
  have h : Free.Cover 30 ([(3,36),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r36_0) (Cheap.HC.of r36_18)) (Cheap.HC.app (Cheap.HC.of r36_25) (Cheap.HC.app (Cheap.HC.of r36_31) (Cheap.HC.of r36_43)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H2_R1.H3 := by
  intro i hi hlo
  interval_cases i
  · exact A325480Modular.seed22
  · exact A325480Modular.seed23
  · exact A325480Modular.seed24
  · exact A325480Modular.seed25
  · exact A325480Modular.seed26
  · exact A325480Modular.seed27
  · exact A325480Modular.seed28
  · exact A325480Modular.Cert.seed_zero (by decide)
  · exact A325480Modular.seed30
  · exact A325480Modular.seed31
  · exact A325480Modular.seed32
  · exact A325480Modular.seed33
  · exact A325480Modular.seed34
  · exact A325480Modular.seed35
  · exact A325480Modular.seed36
