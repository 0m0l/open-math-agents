import OMAReductions.R_oeis_a325480_R1_H3_R2_H2_R1

-- Credit: @mjkang-estrella
/-!
Width 30, seeds 0 through 21. At each node the search tries the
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
private theorem r0_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,0),(2,29)] 0 0 26
      0x1120000000000001dffcffe112f1100000000000015f7debe015f10000000000001f7ffffe010f1100000000000017dffbfe111f111111111111100000000000011c3b238015f11300000000000007effdfc114f2200000000000017efdfbe014f20000000000001ff7ffbe012f11111230000000000001fefdffc014f100000000000009614b0a0000000000000128e9474122f110000000000001fbff7fe011f10000000000001ffdfbfe015f120000000000001fbfddfe111f10000000000000048081000000000000001fa7c5ee121f20000000000001fdffefe012f10000000000001ffbff7e011f0000000000000421080210000000000001bdef7bc023f10000000000001bfbffde112f1130000000000000fdfffde110f11411110000000000001a4fe748015f110000000000001f7dffee015f310000000000001dffbff6011f20000000000001dfffffa010f111111110000000000001be5677c015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r0_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,0),(2,29)] 0 26 59
      0x120000000000000fff7ffa012f1100000000000007fdffbe011f141111111111141111114200000000000007ffffde010f1111100000000000017feffdc111f5020000000000001bffdffe012f = true := by decide +kernel

private theorem seed0 : checkOwnerSeed 30 0 = true := by
  have h : Free.Cover 30 ([(3,0),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r0_0) (Cheap.HC.of r0_26)) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r1_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,1),(2,29)] 0 0 21
      0x30000000000005feffdfd011f3120000000000004bf7efdd114f30000000000005df7fffc115f30000000000005ff7dffc115f0000000000000100421000000000000005ef7b9ed123f0000000000004df7dbfd016f11111114100000000000010500a4100000000000004b81712c121f4230000000000001ffdffcd112f0000000000001ffdfffc015f0000000000005ef5dfdc015f1220000000000004fff7ff9012f130000000000004fffddfd014f230000000000005effdff9111f1110000000000005fffdfbd010f10000000000005dffdff9010f20000000000004af757b8012f12410000000000005e7ff3fd012f1210000000000004ffdfdfd015f1110000000000005dfbff7d111f1111110000000000005ffbff79111f0000000000004de76f39012f0000000000005fffffbd010f410000000000005bfbffdd112f11120000000000005ffbdfdd112f11110000000000001aef435d015f210000000000001ffdffed012f110000000000005fbfbff5015f110000000000005fd7fff9114f110000000000004ff77fb9012f210000000000001ff77ffc015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r1_21 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,1),(2,29)] 0 21 59
      0x1120000000000001ffdffec012f21400000000000017ddf6f8015f120000000000004fff7ff9012f11100000000000057f7fefc015f1111111411100000000000059d4df38015f10000000000005efff7fd012f10000000000005f7feffd011f20000000000005fbffff5015f410000000000005fdfdbfd111f210000000000005fd7dff8015f = true := by decide +kernel

private theorem seed1 : checkOwnerSeed 30 1 = true := by
  have h : Free.Cover 30 ([(3,1),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r1_0) (Cheap.HC.of r1_21)) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r2_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,2),(2,29)] 0 0 25
      0x2000000000000defff7fb012f1000000000000df7ffbfb012f1000000000000dedffffb114f11000000000000dfdff7fb114f111000000000000de57f2bb012f12000000000000dff7ffbb012f13000000000000cfddfffb214f2000000000000cffdffbb011f12000000000000cfff7ffb012f10000000000000210842010000000000009def5bda022f21112000000000000deffddfb111f11000000000000dbffdff3010f20000000000009bbcdde2012f110000000000009ffff7fb015f11000000000000dfbffdfb012f2000000000000d7fffefb015f1000000000000dbffff7b015f000000000000dfffffbb010f10000000000005effffd8114f10000000000009effffda114f11111111120000000000005ffffedb010f111000000000000dfbfffd3014f0000000000000f487a43012f210000000000009ffdffeb012f11211100000000000057bbeef3015f10000000000005bdffff9214f20000000000005efff7f9011f10000000000005d7ffff9210f22220000000000001f7eddf9213f20000000000005fdffbf9214f10000000000005dfffdf9210f0000000000005a7fd9f9111f00000000000008421080000000000000017bdef7a123f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r2_25 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,2),(2,29)] 0 25 59
      0x1100000000000057ffbff8012f11111100000000000017e5e6f8015f1110000000000009ff6f7fa015f1000000000000cfff7ffb012f11000000000000cff77dfa015f00000000000042025012100000000000095fdafe9022f222000000000000d3efdfbb013f20000000000004012009010000000000009beddf6a022f1112000000000000cdff7ffb012f1000000000000ddffdffb110f11200000000000095df16bb015f = true := by decide +kernel

private theorem seed2 : checkOwnerSeed 30 2 = true := by
  have h : Free.Cover 30 ([(3,2),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r2_0) (Cheap.HC.of r2_25)) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r3_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,3),(2,29)] 0 0 21
      0x122000000000000dff7ffb7012f220000000000015ffbffd7012f220000000000019ffdffe7012f112000000000001ddffbff7011f23000000000001ddffcff7012f11000000000001dfffdfb7010f000000000000081001022000000000000d5eddab5025f000000000001084200841000000000000d7bdef73023f1130000000000019ffff777114f000000000001deeff777012f110000000000015ffefdf4211f10000000000015feffdf7011f2000000000001dfdffef7012f21000000000001df7ffb77012f1000000000001db7fff67015f000000000001dfffffb7010f14111220000000000015ff9ffd7112f2000000000001ddffbfd7011f11000000000001d4b9be97015f2000000000001d7ffffe7010f411000000000000df9fbff3015f11111140000000000005cef5f95015f111111111100000000000013e3e674015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r3_21 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,3),(2,29)] 0 21 59
      0x11211000000000000db7fdf60015f1122220000000000005dfbf7e4013f20000000000001200900420000000000014cfb67d0022f0000000000000210842030000000000011def7bd4123f220000000000011ffbffd6012f220000000000018fff7ff2012f1100000000000018530302200000000000107a864f4025f1100000000000197fffef6114f11000000000001d6ff7bf7115f111200000000000197fff7f7014f1200000000000196fcb7e5012f22000000000001dbffdff6012f11111111000000000001dda8fbb5015f2000000000001deffffd7015f13000000000001df7feff5011f1312000000000000cfdfbf70114f000000000001df9ffff7015f2000000000001dfcffef7112f31000000000000dfdfdbf7111f13000000000001dfdffe77112f3000000000001dfdffeb7112f10000000000001fdffbf6111f000000000000df8fdb36016f = true := by decide +kernel

private theorem seed3 : checkOwnerSeed 30 3 = true := by
  have h : Free.Cover 30 ([(3,3),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r3_0) (Cheap.HC.of r3_21)) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r4_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,4),(2,29)] 0 0 13
      0x2000000000003ddffefef012f320000000000039fbff7ef114f3000000000001dfbff7ee011f1214000000000003cff9fdef015f2000000000003dfdffeef012f1212000000000003cfdfbf6e014f000000000002c2ec904600000000000011d122f29126f2431000000000000010842001000000000003def7bd8f222f0000000000025ff3ff8f012f450000000000034fffffcc110f1220000000000035f7bffcf112f0000000000004210840100000000000039dcf7bce123f1112000000000003ddffefcf012f141000000000000d7feffcb111f20000000000015e572bca015f10000000000015ffeffe4312f1111100000000000157bbeee7015f310000000000009ffdffeb112f10000000000001f7fffec214f310000000000001bff7fed111f130000000000001fbff7ee011f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r4_13 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,4),(2,29)] 0 13 31
      0x11110000000000000210840030000000000039def7bce023f40000000000039eef77cc015f411000000000003cfffffcf110f20000000000034ffb7fcb012f000000000003d7ffffef010f2200000000000000c006001000000000003db3fd9ee022f000000000000010842001000000000001dcf7bde0322f4141111241130000000000018cec6763012f2000000000003deffffed010f3000000000003dd7fffaf014f12000000000003dd7febef012f22000000000003df3ff7ef214f3000000000001dfbff7ee011f3000000000001dfdffee0112f30000000000035fdffeec112f1120000000000010008200120000000000005fd78fea025f122000000000002dff7ffaf012f120000000000039ffdffef012f111000000000001dfffdfe0215f2000000000002dbffdfef114f2000000000002df7fdfef114f2000000000002dff7dfef114f130000000000039ffddfef011f12000000000002dfffddef114f30000000000001ffddfee211f000000000001db715dee111f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r4_31 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,4),(2,29)] 0 31 59
      0x111111000000000001dfbff7e0011f0000000000019f3db7e0015f1210000000000029fffd7e8015f0000000000015fffffe0015f11120000000000035fdffeec012f1111110000000000000108420000000000000035ef7bd6c323f110000000000005ffbff68311f0000000000014b4da968215f = true := by decide +kernel

private theorem seed4 : checkOwnerSeed 30 4 = true := by
  have h : Free.Cover 30 ([(3,4),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r4_0) (Cheap.HC.app (Cheap.HC.of r4_13) (Cheap.HC.of r4_31))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r5_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,5),(2,29)] 0 0 9
      0x141211410000000000074bbfed57015f2000000000007ddffff9f015f4112411000000000002cb7fdd4f015f4214000000000000dfbf9fd7015f11111000000000000dffbff5b011f00000000000000a800112000000000000da52ff4a025f2100000000000047ffbfdd112f100000000000004210840000000000000059def79d123f1111420000000000005fbffddd012f11400000000000045acf895015f11110000000000001df77f9e015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r5_9 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,5),(2,29)] 0 9 30
      0x121000000000007cf7ffdcf015f1000000000007d7feffdf011f110000000000004020084420000000000079ddbf79b025f1000000000007defff7df012f1000000000007df7fffcf015f2000000000007dfbfffd7015f000000000000100040810000000000007cddfbf5e124f112000000000007dddbff9b015f11000000000005deeeffd0115f2000000000005dfefff5f012f2122000000000007dfe7fedc114f0000000000079ff7fedf011f1000000000007dff9ffdf015f233000000000006dff5ff9f011f000000000007cffdff9f011f112000000000005dfffbfdf015f211122000000000007dbf7dfde112f1143000000000003deffdfcb111f30000000000001bffdfde112f000000000006d673dece015f141111112000000000007defff5df112f1220000000000078776f0ce015f222000000000007df7dfbdf112f12000000000001dfeffbd5114f0000000000075efdfbd7014f42110000000000074fffe9df015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r5_30 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,5),(2,29)] 0 30 59
      0x0000000000020000c0002000000000001dfff3fc0025f11141111111000000000005dd14bb80015f0000000000000210840030000000000069def7bd8023f10000000000004010840030000000000069def7bd8023f22000000000006defeffd0312f21000000000002df7fefd8011f1111111110000000000069417f280215f111110000000000075beeef5c015f111110000000000039ffdffce012f0000000000071f7fe7ce015f = true := by decide +kernel

private theorem seed5 : checkOwnerSeed 30 5 = true := by
  have h : Free.Cover 30 ([(3,5),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r5_0) (Cheap.HC.app (Cheap.HC.of r5_9) (Cheap.HC.of r5_30))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r6_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,6),(2,29)] 0 0 15
      0x00000000000408102000000000000000bd7ef9fbf123f1000000000007df7fdf80214f000000000007dfffdfbf116f00000000000fdfffefbf110f300000000000f1ffff7bc114f3300000000000f9f7ff7bf114f33200000000000ddfffb7bf014f3300000000000f5b5eb7ad112f3000000000007dffffbbf116f00000000000edffffdb8210f333300000000000fdfffedbf210f300000000000fdffffd3f210f300000000000e5bdee53d112f00000000000fdffffebf110f3331300000000000fdfffef3f210f3300000000000f5bdce73d112f5000000000006dfffdf98014f0000000000010421088030000000000065bdef71c222f11112000000000005dfffbf9f014f000000000007dffffd9f210f10000000000065b6f3d97114f2000000000000084210803000000000000d7bdef30022f10000000000000c200804300000000000153def7b0222f13111000000000001dffffdb7210f0000000000005b6f3db7114f222 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r6_15 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,6),(2,29)] 0 15 22
      0x22300000000000fdf5fffbb114f323000000000007dfdeffbf014f300000000000fdfdffbbb114f2300000000000e5f52fb97111f1231113300000000000088005400000000000000a57652bba124f3000000000007dff7ffbf116f100000000000084210802000000000000f5bd8f7bd122f000000000007dffdff80310f51115400000000000adef5bda8312f1100000000000108401084000000000000ed7bcef3b122f2200000000000fdbfddfbe011f3200000000000bdffdfdbe114f3300000000000f9ffdff2f111f000000000006cbfcdd3f015f3000000000007dfdeffbf114f1230000000000000e900708000000000000fd146f8a3124f23300000000000fc7ff7fbb111f3300000000000fcdff7fbb111f200000000000edfef7fbf114f13300000000000fcfff7ebb111f2200000000000bd5e77ebc015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r6_22 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,6),(2,29)] 0 22 28
      0x1000000000007d77fff80214f000000000007d7ffffbf116f1300000000000ddbfffb30114f21222200000000000f5bdef7bd012f200000000000d9b7edfbf114f33333000000000003ddffffaf114f300000000000f59def7ad112f00000000000fdeffffbf110f2300000000000ddf7fffa0114f23333300000000000fdf7ffdaf114f300000000000fdf7ffeaf114f30000000000095b5ef4bd112f13111110000000000001fb7ffbe211f00000000000814040a020000000000003cb29e5b4124f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r6_28 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,6),(2,29)] 0 28 35
      0x3433200000000000bdfffafa0313f300000000000b5bdeb7a0112f300000000000dd7ffffb0210f3433400000000000d539ef7b0112f44300000000000eddffffb8014f33300000000000e51def7b8112f3314300000000000f5bdaf7bc112f10000000000079ffdff80111f3343300000000000f9ffffbbe210f30000000000071bdef3bc112f3000000000007cfff7f80111f100000000000ecfff7fb8111f00000000000100421084100000000000ec7bdef3b022f11200000000000fcdff7fbb111f200000000000fceffffbd010f00000000000fcf7fffbf014f200000000000fcfbfff9f014f2200000000000fcffb7fbb111f200000000000fcffdf7bf114f2200000000000fcffe7fbb111f2200000000000fcfff5fbb111f231122000000000007cfdfbe3e113f100000000000fcffff73f114f000000000002008421082000000000005cf7bde97122f000000000002008421080000000000001cf7bdea7122f1000000000001cffff7b7114f000000000006c038dc07015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r6_35 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,6),(2,29)] 0 35 59
      0x000000000003dfffff80210f34333000000000007dffffd80310f0000000000035bdef580112f = true := by decide +kernel

private theorem seed6 : checkOwnerSeed 30 6 = true := by
  have h : Free.Cover 30 ([(3,6),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r6_0) (Cheap.HC.of r6_15)) (Cheap.HC.app (Cheap.HC.of r6_22) (Cheap.HC.app (Cheap.HC.of r6_28) (Cheap.HC.of r6_35)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r7_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,7),(2,29)] 0 0 9
      0x12000000000007dfffff3f016f000000000003dfffff40115f1000000000005dffbff50311f1114111141111121000000000001dffeff57012f000000000001c0393c07015f000000000001410a084010000000000029ef5f72f022f14111000000000001dffaff77211f141000000000001da3ebf47015f120000000000009ffdff7b210f000000000000dff9ff7b111f120000000000005bfdff7d214f1140000000000001fefff7c211f0000000000005ff9ff2c111f10000000000001ffbff7e111f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r7_9 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,7),(2,29)] 0 9 23
      0x11114200000000000fdeddff5b015f200000000001ddfefff7f012f2200000000001edff7ff3f012f1200000000000fdffdff7f015f200000000001fdffeff77012f12200000000001fd7ffbf7d012f414200000000001ddffedf70312f4141112400000000001fd9ffdf7e112f1112200000000001fdbdfdf7e112f1111300000000001fdffedf77012f11300000000001fddffcf7f012f13100000000001edfdfdb7f011f111000000000002040810001000000000005dbf7cf5f024f1313000000000001d7efdf37114f4000000000000deffdf7b111f10000000000005ffbdf7d211f150200000000001f5fffef7f015f421300000000001fd6ffb77d012f1411111112200000000000f8f99f173015f421111114100000000000f5feffd3f111f2200000000001bc5e77c3c015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r7_23 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,7),(2,29)] 0 23 33
      0x211000000000000010020202000000000016defadf58025f2222200000000001d5bf7ef5c013f100000000000f5fffff3c310f10000000000075ffffb5c314f00000000001e5ff3ff1c012f1300000000001f9ff7fe7e011f200000000001fcfffff5f010f24100000000000100421004000000000001ed7bdcf7b123f12400000000001e97dfd67b015f000000000001dbffff77114f00000000001fdbffff77010f21300000000001dddffff30114f44300000000001f9dffff3e114f4300000000000fdcffff7f215f11111111400000000001fddffef7b110f300000000000fddfff77f215f00000000001fddfffb7f014f100000000001fcdfffd7f014f333130000000000041420a105012f123300000000001bdf7fef7d011f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r7_33 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,7),(2,29)] 0 33 59
      0x000000000008080101001000000000007d7fefe00026f1000000000015dfefff40012f1111000000000015dfeebb40015f42111200000000001bddfeff60312f111111100000000000319f8e320215f44100000000001d5ffeff70312f11200000000001ddbffdf70012f1114111100000000000943d92c70015f = true := by decide +kernel

private theorem seed7 : checkOwnerSeed 30 7 = true := by
  have h : Free.Cover 30 ([(3,7),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r7_0) (Cheap.HC.of r7_9)) (Cheap.HC.app (Cheap.HC.of r7_23) (Cheap.HC.of r7_33))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r8_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,8),(2,29)] 0 0 11
      0x141111500000000003edfdffcff110f1500000000001edffffc7f110f142000000000037cb1efc63015f100000000001dd7fffe70214f41112100000000000845422a1110000000000151aa8d446022f111400000000000fc5fffcbf015f3410000000000075ffffedc210f1211111114110000000000015ffffed7210f40000000000004dc26e13112f1000000000003d7fffeef115f210000000000008020900020000000000005fdd6efb025f20000000000005fdffefd112f2 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r8_11 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,8),(2,29)] 0 11 26
      0x421113200000000001bd9fb7e3f015f1132200000000003f5efdfaf7014f1200000000002fdcfdfe9f015f1141112000000000033dfde7efb015f2300000000003f5feffcff011f2200000000003edff7febf012f200000000003fdffbfe7f011f200000000002fdffdfeff015f1200000000003bdfff7eff015f32200000000002fddffbef7011f442500000000002fd7ffdeff110f4111111413300000000002ad5655aac015f42100000000003d5fffaeff015f442100000000001f5efff6fc112f211111111111230000000000170732e0e6015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r8_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,8),(2,29)] 0 26 59
      0x1111400000000001b5fff6a00215f400000000000010020200200000000002fcffdf880025f511000000000007dfbf7e00314f11000000000037d7fefec0011f111100000000001796fbf2c0215f00000000000001084200100000000003bdef7bce0023f211111100000000003ddbffdef0012f10000000000345fee8ef0015f24114200000000003adbd7deb8012f111111300000000000f5dfffeb8115f00000000000101002020200000000003a5cff4a9c025f0000000000011002400a100000000003e8ffdbef4026f200000000003fcffffcff015f00000000000210842008000000000003dc77bdef7123f3100000000001ddbeffe7f012f00000000003fdbfffe7f015f = true := by decide +kernel

private theorem seed8 : checkOwnerSeed 30 8 = true := by
  have h : Free.Cover 30 ([(3,8),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r8_0) (Cheap.HC.app (Cheap.HC.of r8_11) (Cheap.HC.of r8_26))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r9_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,9),(2,29)] 0 0 13
      0x3333200000000007bdef7adef112f500000000007bcffff5e0113f33300000000007ddfffb5ff014f3000000000003cffff5ef113f00000000007bdef7b5ef112f3333300000000007bdef7b9ef112f51000000000017dfbffc00211f500000000003f9bfffcfe213f2400000000002fdf7ff8ff011f2000000000037dffefcff014f4000000000000dfdffcfb111f00000000001f9f7efcfb113f100000000001bdbfffd60213f33200000000001fcfffbd7f214f3000000000003dbfffd6f114f00000000001bdef7bd6f112f100000000000f9bfffdbe213f12000000000007dffefdbf014f4000000000000dff7fdbb111f00000000000f9f7efdbb113f4200000000000002c0140030000000000075d3be9dc221f1000000000007d3fffddf213f33132000000000007dfffe9df314f1000000000007ddfffd9f014f34000000000000dbfffddb213f00000000000356f6ad8b112f3000000000002dffffdef110f3333000000000001def7bde7112f3000000000000dbfffdfb114f240000000000001f3ffdfe211f110000000000001fdffdfa014f0000000000001f7efdfa113f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r9_13 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,9),(2,29)] 0 13 21
      0x4500000000005ddfeffdf0114f3300000000007dd7effd7f111f15200000000005fdfef7df7114f13300000000003ddfeffc7f111f33000000000005dfeffd5f111f2000000000079d6ef3cdd015f332200000000007bdef7bdef112f200000000007fcffbfdff115f400000000007edffdfdff110f2200000000007ddbfefdff114f33300000000001f9f7efd7b113f0000000000271214e4420000000000050c9ea193d125f200000000003fcfff7dff110f2000000000028094048020000000000057c6bf35f9121f41000000000077cfffbdc0214f300000000007dd7ffbdff114f300000000007ddeffbdff114f3300000000007ddfffb5ff114f2000000000000100080040000000000057c6bf35f9121f111500000000007adbff4de0313f200000000007ed7ffddff210f00000000007fdbffddff213f33200000000007fcffdddff214f500000000007edffeddff210f333300000000007bd2f49de9112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r9_21 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,9),(2,29)] 0 21 30
      0x100000000007fcbfffdff114f4333300000000007bd6f7bdef112f200000000007f9bfffdfe113f100000000007fdbfefdff113f300000000005f9b7efdfb113f33500000000003eddfbf400113f00000000003fddfffdff116f200000000007fcefffdff014f300000000007fde7ffdef014f200000000007fdeeffdfd014f3200000000007fdeff7d7f113f331000000000001defffd77113f00000000007bce673de7112f300000000007fd77ffdef114f300000000007fdf7fbdef114f40000000000004f7ffdfd214f000000000028114088040000000000057c63f35f9121f32120000000000735fbbfdc0111f333200000000006fdf9f7cfd013f00000000002b161564c20000000000050c9aa193d125f300000000005fdfdefd00311f4500000000007adfdffde0210f2232211200000000007fdfdefdf7011f200000000007edfdf7dff210f222223000000000050c9ca193d115f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r9_30 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,9),(2,29)] 0 30 59
      0x100000000003fdbfffc00114f11100000000001f9f7efc00213f00000000001fdffffd00116f100000000006fcffffd80115f1000000000037dfbffc00211f000000000037dffffdc0116f100000000006bdffefd80311f4200000000007bd7fefde0311f200000000007bdefffdc0014f4100000000007bdbfefde0213f3100000000007b9ffff5e0014f300000000006ad6f6b560112f400000000007cdffffdf0110f00000000000401094000100000000003adef6bc00222f00000000003edffffdf8116f100000000003f5ffefc00310f300000000005f5ffff900314f450000000000775ffbfdc0013f200000000007b5ffefde0310f4300000000007e5ffff9f8314f41100000000007f57ffbdfc010f11200000000007f5efffddc014f2200000000006f5f7ff9fc010f1200000000007f5fdfedfc313f1111200000000007f5ffefdf4010f200000000007e5fff7dfc013f200000000007f57ffbdfc010f400000000007f5fffedfc014f200000000007f1ffff5fc014f444410000000000075ffff9dc314f10000000000035fdffdec013f10000000000015ffefdf4010f10010000000000778ffffdc0214f3300000000007d9ffff5f0114f100000000007f9dfff9fe314f3444100000000007f8ffff9fe214f330000000000719cf3b8ee112f = true := by decide +kernel

private theorem seed9 : checkOwnerSeed 30 9 = true := by
  have h : Free.Cover 30 ([(3,9),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r9_0) (Cheap.HC.of r9_13)) (Cheap.HC.app (Cheap.HC.of r9_21) (Cheap.HC.of r9_30))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r10_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,10),(2,29)] 0 0 11
      0x44411112200000000006fdf5ff9ff212f1114133222000000000036cb06d960015f4111400000000003bd3ff7a7f015f400000000001fdf7ffb7f214f00000000000a0851420a1000000000005d72eb975022f300000000000fdf7ffbbf112f000000000007dffffbdf115f110000000000000400200110000000000039bfddbee022f1114000000000001dfaf7bf5015f333333000000000000094a5290100000000000094a5294a023f0000000000000102000800000000000005eddfbf5223f110000000000005efdfbf5213f0000000000005fdffbf5111f110000000000001ff7ebfe015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r10_11 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,10),(2,29)] 0 11 25
      0x220000000000dfdefff3ff012f20000000000efdf7ffbff012f14411110000000000bf9fd7f3fa015f330000000000ff5feff9ff011f110000000000dfdffdfb00314f0000000000ff5ffdfbfc314f2111320000000000df1ef9f3cf012f40000000000fddffefbf0314f420000000000f7dfeefbff114f5000000000017dffefb7f114f20000000000eddf6efb77012f0000000000081040020410000000000f7cfbf79fb022f120000000000ffd7ffbbfd012f00000000007fdfffd800215f0000000000f7dfffdbc0214f0000000000084210802000000000000f69def5bd8222f50000000000fdddffdbff210f40000000000ffdeffdbfd010f0000000000ffdf7fdbff214f00000000000d0801810000000000000f2d7de5aff124f20000000000fbdfff5bff014f00000000000fdfffdbbf214f3000000000076dc5f5bbe111f1211500000000007bdffff1ff110f40000000000ff8bfff17f015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r10_25 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,10),(2,29)] 0 25 34
      0x4120000000000fd9ffefbf0312f11240000000000fd5feff9f0011f13100000000007ddbffdbf0012f20000000000fddffef3f0312f00000000007ddffff9f0110f1000000000005dffefbd0312f00000000000082001040200000000007c0cef8190025f114330000000000fedbbfdb70015f130000000000400a00500010000000000bf55fbabdc022f41112130000000000fb9f3f73e6015f130000000000ffcfff7bfb012f2420000000000fed7ffdaff015f122230000000000efdd7ffbff011f320000000000bfdddfebff111f1400000000003fddfffafb110f00000000000fddfffbbf114f3300000000003edd4ffaa7111f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r10_34 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,10),(2,29)] 0 34 59
      0x111100000000001000810000000000000006e5f72f800222f110000000000bfdfb7fa00015f1110000000000df5bffeb00215f1110000000000a005002800200000000004f5a7bd380022f0000000000f7dffefbc0012f0000000000008080100020000000000f75f7eebc0025f1130000000000020810408020000000000f9d7ceba60022f = true := by decide +kernel

private theorem seed10 : checkOwnerSeed 30 10 = true := by
  have h : Free.Cover 30 ([(3,10),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r10_0) (Cheap.HC.of r10_11)) (Cheap.HC.app (Cheap.HC.of r10_25) (Cheap.HC.of r10_34))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r11_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,11),(2,29)] 0 0 13
      0x421220000000001bfdddfe7ff112f120000000000ff57dfe6fb015f00000000001410a0810410000000000ebcf5f72fb022f100000000003fdffbf400311f1100000000007ddffef5f0312f200000000003f9ffff5fe115f100000000000401084010000000000007bd6f7b5ef123f11154400000000005fdbff75ef011f1100000000000fdffff5bf010f2200000000003985e734bc015f2114000000000001d7fff6f7114f00000000003bdfdef6f7012f1200000000001fdf7ff77e010f300000000001fdb7ff76f015f00000000000fdffff7bf010f000000000001842100c030000000000045bdef710222f10000000000075efff7dc211f114000000000007def7f7df211f1000000000007defff75f211f40000000000001efff7de211f0000000000055eb7f75e111f1000000000001dfbff7e0211f2311140000000000039ffff76f214f30000000000018fed776b012f000000000000108421001000000000001cf7bd6f7023f33000000000000deffd7fb011f0000000000005efff7fd211f3120000000000001ffff77d214f40000000000001efff7fc211f0000000000005eb7f77c111f30000000000001efff7fe112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r11_13 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,11),(2,29)] 0 13 25
      0x20000000001dfdefff7ff012f112444111320000000001fbdfddf6ff112f1230000000000005fdff6fd112f00000000004fcfc9f5f9015f220000000001fddfeff77f012f220000000001fedff7f7bf012f14450000000001ebdffdf7e0114f220000000001efddfdf7ff114f1130000000001f7dffcf7ff014f30000000001ff5ffde7ff014f23220000000001ab9d5ce2e7012f11210000000001fdcfff77f0112f111220000000001b9dbf7377e015f4220000000000ffd7ffb7fd012f100000000017bdfffd400210f10000000001df9fffd700214f50000000001f3dfffd7c0210f0000000001000408102030000000000fddbf7c7d0023f50000000001fbcfffd7ff210f20000000001ff9bffd7ff214f20000000001ff9dffd7ff214f320000000001f7dfbfd5ff011f20000000001ff9fdfd7ff214f120000000001ff9ffdd7ff214f40000000001ffdffed7f7011f50000000000fbdfffd3ff210f3500000000003bdfffd6ff210f34000000000003deffd7ef211f40000000000019fffd7f7214f223000000000155c994d0c0111f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r11_25 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,11),(2,29)] 0 25 33
      0x1113300000000000a0050028020000000001f0df87f438022f42140000000001ff4ffff7dc010f11111100000000001f5ffbf77c011f0000000001dd0bfba57c015f150000000000ff97ffb000012f152220000000001f78fdfb77e014f10000000000019fbff7f6211f10000000000ff9f9ff7f2015f2120000000000ffcffff3df110f20000000001efcffdf1ff015f24211123300000000006fd7cdf6f9015f30000000001efdbfef780312f221220000000001ef5bdef7bd013f2221111320000000001bfddff67ff112f20000000001ffddffb7fb110f31000000000077ddbff5ff012f1210000000000f989df353b015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r11_33 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,11),(2,29)] 0 33 40
      0x22000000000177dfffe400010f111111000000000077c5cef400015f0000000001bbdffff600010f20000000000bfdfdff600014f40000000000024012000000000000001b99fccf600222f1111150000000000dfdffef300312f0000000000010c00210000000000001da52ff4200225f0000000000011088840020000000001eecf777380022f4410000000001f5dfbff7c0211f4111341000000000017dffbf740311f0000000001c5de2ff140012f2111400000000007bdffff5a0310f0000000001f3cffe75e0015f21210000000001fd5fbff7f0111f111220000000001f9dfdff6f0012f240000000001fd9ffdf7e0012f1110000000001fddfbfe7f0111f1200000000003ddfeff670112f10000000000e9571d26e0015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r11_40 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,11),(2,29)] 0 40 59
      0x10000000000fddfbff000011f11120000000000bfdff7f000014f420000000000fcd7e6b000212f = true := by decide +kernel

private theorem seed11 : checkOwnerSeed 30 11 = true := by
  have h : Free.Cover 30 ([(3,11),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r11_0) (Cheap.HC.of r11_13)) (Cheap.HC.app (Cheap.HC.of r11_25) (Cheap.HC.app (Cheap.HC.of r11_33) (Cheap.HC.of r11_40)))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r12_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,12),(2,29)] 0 0 13
      0x420000000001ff5dffe7ff214f0000000001280941420a1000000000097d4bea5f5022f24510000000000efdf7f6bff112f300000000007bdfff6bdf016f500000000006f5fffed80214f5000000000073dfffede0210f5000000000075dfffedf0210f00000000000204080020000000000007ddb77eddf223f15000000000077dff7edff210f4000000000007cfffeddf114f3000000000069df67eddd111f300000000003fddffeeff112f300000000001fddffef7f112f00000000000108420084000000000000ed7bdef3b123f3000000000007ddffefdf112f410000000000001480a40510000000000038b7d4bea022f4340000000000015ffdeff7214f110000000000010008004010000000000009df4efa7022f3000000000000ddffeffb112f22 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r12_13 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,12),(2,29)] 0 13 21
      0x130000000003fedff7eff0015f20000000003fedff7efbf012f40000000003dfdffbefff015f444220000000002ffddfdefff110f40000000003ffdefdeffd010f430000000001efdffde7ff114f2200000000039b9cdde6ef012f200000000037fdffeefff010f4210000000001f7cfff6fc0112f2441111111412222220000000001f1813e2427015f4421230000000003fbdfdfaeff012f4000000000001ddffaff7111f20000000000fddf9faff3015f44444450000000003f7dfffcf80310f4442440000000003ffcfffcfdf010f2120000000003bfddffcfff012f111111120000000002ffdffdcfff010f1114100000000002108420084100000000005ed7bdcd7b223f22222232250 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r12_21 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,12),(2,29)] 0 21 31
      0x40000000003ff9bffef7e110f20000000003ff9f7fe7fe115f30000000000240000012010000000003db9b7feedc026f122214240000000003ffd7ffcfef110f3300000000023fd1ff8ffc012f33300000000036fdbbf6c00313f2200000000037fdbffcffe012f4224111111233300000000030fdd61ebac015f124112300000000036fdf6defed015f100000000001000408000100000000036fdf9f6c00324f40000000003fedfdfebf8111f310000000003fbdbdfeeff112f00000000008400084210100000000037bded7adef323f530000000002ffdf5feffb115f230000000003fbdf9feeff112f220000000003fbdfcfeeff112f530000000002ffdfd7effb115f0000000000081000408100000000003f7cfdbaf7e124f320000000003fbdfdeeeff112f30000000000fedfdfebff111f34000000000000dfdfebf7111f00000000037eda02ebf7016f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r12_31 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,12),(2,29)] 0 31 40
      0x1500000000037fdfdfe800314f0000000002531698a4002000000000128c9474800122f20000000003bfdfffec00016f2150000000003df5fffeb00314f10000000003dfd7fbef00114f11450000000003dddfffaf00014f0000000000040020010000000000002da57d2ae00222f40000000000008084040020000000003ef5f7aeb80022f110000000000104203084020000000003e71d7ce780025f100000000020200c0400020000000001f9df3f2fe0025f1300000000008104082040200000000025412a085000000000000128c9474a30132f2142100000000000edff7efb8112f0000000002fedddfcfb8015f130000000000ff5fffe7fc015f0000000000001200024020000000003ff0dffe5bc025f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r12_40 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,12),(2,29)] 0 40 59
      0x4000000000088d446a00020000000001770bb84000022f30000000002ffdffbe800211f = true := by decide +kernel

private theorem seed12 : checkOwnerSeed 30 12 = true := by
  have h : Free.Cover 30 ([(3,12),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r12_0) (Cheap.HC.of r12_13)) (Cheap.HC.app (Cheap.HC.of r12_21) (Cheap.HC.app (Cheap.HC.of r12_31) (Cheap.HC.of r12_40)))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r13_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,13),(2,29)] 0 0 7
      0x100000000000edff7dfb8112f111000000000007dfffdf9f310f200000000000edc7fdf8f015f444000000000006dffbdf58311f440000000000079ffedfd6312f44400000000000757fbdfdf112f11442000000000003df7fcfdd011f144000000000003dfdfdedf012f111114112214000000000000d7fedfdb111f200000000000284125482015f110000000000039ffddfef012f1000000000001cfffdbf7314f311000000000001cf7bdef7013f2000000000000dfdfdffb015f0000000000001fffdffc015f1110000000000005effdff9011f1140000000000005fdfdefd012f1411111110000000000000421084000000000000005bded79d123f111000000000000120e0241015f11100000000000017f7defe015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r13_7 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,13),(2,29)] 0 7 17
      0x200000000037fdffedc00111f00000000077fdffedfff010f20000000007fbdfff5fff015f421120000000007dddefb9fdf015f220000000003bfddffcfff012f44141220000000001fbdfdfd6ff012f240000000001ff9ffdd7ef012f2120000000000ee97ddd2fb015f410000000000efdf7fdbff012f1200000000003fcfffddff115f21400000000006fddff9df7011f15000000000077dfffcdff010f12200000000007f4dbfc9b7015f4200000000003bdfdfdeff012f2100000000001bdffbdf60111f00000000000401084210100000000001bcef79d6f323f100000000001fddfbdf7f111f100000000001fdf7bdf7f111f100000000001fdfebdf7f111f12200000000001ddfef5f7f112f100000000001fdffbdd7f111f4000000000007dffbdf5f111f00000000000bcd6b5d5f016f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r13_17 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,13),(2,29)] 0 17 26
      0x222230000000007ff5dffdfbc114f414120000000007ffddfddffb110f10000000001084010842100000000002f79def4bde122f40000000000ffddffdbfb110f44000000000007ddffdf9f114f110000000003ab1d58cac7012f20000000007ffdeffdffd010f221114443000000000003df7fcfdd111f20000000003ff5a7fcf4f015f142111414400000000001edfdfdb7f111f420000000002ffd35fda6b015f1420000000007bfdff7dffe015f0000000000040810000010000000005fbd7ebd000023f0000000005ffdffbdfff010f144111220000000007ff9fdddfef112f122220000000006edc5dd9cbb015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r13_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,13),(2,29)] 0 26 35
      0x0000000004020880c10020000000003f9d77f1ee0025f2220000000007f9dfdfdef0012f110000000000280005000020000000006d5dfda9bf0025f2100000000077edfefdff8015f24422212240000000003ff5dfedff4312f111111410000000007421de853bc215f22114110000000005df9fbbd3f6015f20000000007ffcfffdfdf010f20000000007ffd7ffdeff015f4223200000000037fdbffcffe112f1000000000007dbffdf5f114f0000000006fddbf7cfdf014f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r13_35 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,13),(2,29)] 0 35 59
      0x0000000003ffdfffc000016f411400000000017fdbfed000212f50000000002ffdffdc000110f211150000000006ffdfdbd800311f200000000067fdfefd800014f40000000002e9df4ed800212f1500000000075fdeffd400012f200000000077edff7dc00012f100000000010280305000200000000065c5fcb8c00025f0000000002020048400020000000005bddfb79e00025f10000000007d7deffdf00011f1140000000007d7ddfedb00215f20000000002001040020020000000005efcfbddd80025f1110000000001f7dffed7c0312f0000000002800151000020000000005769eaed7c0025f = true := by decide +kernel

private theorem seed13 : checkOwnerSeed 30 13 = true := by
  have h : Free.Cover 30 ([(3,13),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r13_0) (Cheap.HC.of r13_7)) (Cheap.HC.app (Cheap.HC.of r13_17) (Cheap.HC.app (Cheap.HC.of r13_26) (Cheap.HC.of r13_35)))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r14_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,14),(2,29)] 0 0 19
      0x555500000000077bdef38000312f0000000007ffdffbbfff116f33000000000fbfdffdba00314f443350000000007dfdffd9fff210f2300000000003ddffdbeff214f2000000000f39def59cef112f5000000000fdfdffeaf00313f000000000fdfdffebfff110f432000000000fdddfff3ff0210f3000000000fffcfff3dff014f3333300000000003fcfff3efb111f23000000000f79cef73ce7112f430000000007bfdfff9a00314f30000000007fddfff9ff0214f32300000000077fdfef9ffd014f33300000000003ddfff9eff214f3000000000739dee79cef112f210000000000ffd7ffb000211f3433335120000000001df5efbb7df011f50000000001ff5fff37ff213f50000000001ff5fff97ff213f3200000000003bdef315ef112f2222300000000000f5fffbfbf114f334000000000007df7fbfde315f32000000000005dffbbfdf214f33000000000003de73bdcf112f2324000000000001d7efbff5211f321220000000000019f7ebdf3012f33000000000001dee6bde7112f222 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r14_19 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,14),(2,29)] 0 19 28
      0x20000000007ffd7ffbfff116f5550000000006fddbf78000113f0000000007ffdbffbfff116f22223000000000bfdddffbef0114f24000000000fbf5dffaffc111f24000000000fbf9dffaffe111f2000000000fffcdffbffb110f2000000000fffd5ffbbff014f22000000000fbfd9ffafff111f32000000000bffddf7beff114f2000000000fffddfbbffb110f2000000000fffddfebffb110f30000000003bfddffafff111f340000000001bfddffa7ff111f340000000000bfddffabff111f200000000007fddffbdfb110f00000000003fddffbeff114f400000000001fddffaf7f111f500000000000f5dffbfbf214f3000000000f9501f2a03e015f230000000007efdeffbf80114f454000000000dffdedfbf7f113f340000000001ffdeffb77f113f33000000000f6bded7b5ef112f423000000000bbfdf7fbe00114f23352000000000effdf7bbfbf113f30000000007fddf7f9fff214f3300000000073bde739def112f000000000408102000810000000000bf7cf9fbf7e123f30000000007ffdfdfbfff116f4000000000fdfdfefbfff110f43000000000f7fdff7b800314f43000000000fbf5ff7bffc114f323000000000dffdfb7bff7014f32000000000fbfdff6bffe114f233000000000d7b5eb6bdaf112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r14_28 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,14),(2,29)] 0 28 37
      0x50000000007efdf7f8000111f21000000000eefdf7fb800111f2000000000084010802000000000000f69def7bd80322f122000000000befdefebf80311f22000000000fefdfdfaf80314f210000000003efdfffaf80314f400000000046d5e8dab80215f30000000007f7dfffbfc0116f4443000000000bfbdf7fbfe0014f34300000000077bde73bde0112f45000000000f7ddfffac00313f333000000000ffddffebff0214f33000000000d79def6bde0112f4000000000fdedfffbff8110f000000000010000210003000000000f6f5ffdac00124f000000000fdf5fffbf00113f43330000000003ff5fffaffc213f333000000000f4b5ef7a5ec112f3000000000f7f9fffb800314f445000000000fbf9ff7bffe014f500000000007f1fffbdfe213f30000000000059fffbfde214f3000000000f7b9ef7bdce112f3000000000f7fcfffb400113f244000000000fffc7ffbfdf110f3000000000fffcbffbdff114f3333333000000000f6bc2f7b5e9112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r14_37 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,14),(2,29)] 0 37 59
      0x4444400000000076bdef78000112f434443400000000097b5ef6a000112f44445000000000dffdf7fa000313f4400000000057bde73b000112f443344400000000067bdee3b800112f42000000000f7fd7ffac00313f422000000000b7fdff6bc00311f000000000f7bd6f7bc00112f3444000000000fbfdff7be00014f44000000000f33def7b800112f433444000000000f5bdee7bd00112f = true := by decide +kernel

private theorem seed14 : checkOwnerSeed 30 14 = true := by
  have h : Free.Cover 30 ([(3,14),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r14_0) (Cheap.HC.of r14_19)) (Cheap.HC.app (Cheap.HC.of r14_28) (Cheap.HC.of r14_37))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r15_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,15),(2,29)] 0 0 18
      0x443424000000001ffbd7fd7ffe113f3330000000003fbdffd6fff214f2233000000001ed795ed6bda112f43333333000000001ef79dee7bde112f43333332000000000ef79def3bde112f4333240000000005ffcfff5ffb211f20000000007fbd7ff5fff214f3351430000000006ffdfdd5bfb314f333330000000002f785ed5bd2112f433333230000000002f79def6bde112f230000000000bfdfff7bff110f00000000003fdfff7c00210f31200000000007ecfef7df8114f333200000000006fdffd7dff014f500000000007edfff5dff213f312200000000001fdbff7d37310f330000000000369ded595e112f22400000000000fcfff7dbf014f300000000000fcfff7fbb111f2440000000000038fff7fea211f32000000000003dfbf7fe7014f344000000000003cfff77eb211f3330000000000039daf73ce112f2222 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r15_18 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,15),(2,29)] 0 18 26
      0x4443000000001fff5dff7bfc314f34000000001fffdcff7ffb110f34000000001f7fddef7ffd014f33333000000001ee71cef739e112f220000000016009005002c00000000009df4efa77d3121f3000000000ffbdf7f0000215f000000000fffdf7f7fff116f4433000000001ffbdbbf7fff214f333000000001dffdebf7ff7114f333333000000001ef798af7bcc112f4422223241222000000001ffbdf9f7eff111f222222233330000000014325a864f50115f4333333000000001ef79def7bde112f1000000001fbfdff77fff110f5000000001ef7dffb7800113f3333333000000001ef79deb7bde112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r15_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,15),(2,29)] 0 26 35
      0x4343433000000001ef39def7bc0112f4442000000001fbcdfff7ff0210f3432000000001ffddffd7bf0314f333000000001af49ded7b50112f444000000001ffe9fff7ff8213f34433000000001eb69def5bd8112f43000000001fef5fff6f80114f32000000001dff5fbf7ff4014f30000000017ef5fbf7efc113f2000000000fff9fff7ffe116f221330000000017efcfbf7efd113f433333333000000001ef795ef7bda112f2224422223000000001f7f5bff5ffc111f2000000001fffd9ff7ff7110f2000000001fffdaff7ff7110f13324000000001efddbf76fdf113f322000000001f7fdbfb5ffe111f000000000210802108420000000001def5bdc77bd122f2000000001fffdbfe7ff7110f3400000000077fdbff5ffe111f20000000003ffdbff6dff114f40000000000108021084030000000000ef5bde73bd122f400000000001edbff7f7f214f400000000000fdbff7dbf114f44000000000007dbff5fde111f000000000001dbff7ff7110f300000000058658b04b16015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r15_35 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,15),(2,29)] 0 35 59
      0x414000000000162c58b0000200000000068d1a340000123f14000000001162c58b0000200000000068d1a344000123f5000000001b7fdfef6000014f000000000108420000002000000001af79def6000122f1000000000dfedfff0000214f000000000dffdfff7000116f000000000008421000002000000001ef79def7800122f333000000000120401010002000000001e579def6800122f4344433000000001eb59def7a00112f2215000000001fd7dfff6f00314f54000000001fdbdfdf7e00011f000000001084010842002000000000f5b5ef73d00322f12000000001fdfddff6f00314f255000000001bdfdffc7f00311f5000000001fdfdffe6f00314f0000000000010842000030000000003ded7bd6f00022f250000000000dfdfff6b00314f000000000bc31d7c6300215f444342000000001fefdfdf7b80314f34500000000006fdfff6d80313f000000001ee39dcf7980112f5000000001ef7dfbf7800111f4432000000001ff7dfdf7bc0314f43000000001ef799cf7bc0112f = true := by decide +kernel

private theorem seed15 : checkOwnerSeed 30 15 = true := by
  have h : Free.Cover 30 ([(3,15),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r15_0) (Cheap.HC.of r15_18)) (Cheap.HC.app (Cheap.HC.of r15_26) (Cheap.HC.of r15_35))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r16_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,16),(2,29)] 0 0 17
      0x43000000001ffddffe7ff0213f3354000000001bffdefe7ff7211f23000000001f7bcb7e5fe0010f000000001ffbcb7e7fe0210f622000000000005cf6a7f5f011f88000000000000477a3fdd011f000000000007cf6a7fdd012f66000000000007cf3a7edd312f000000001ffbcf7e7fdf014f2122300000000017bdb7a57e0010f0000000001fbdb7a77e0010f22000000000005df6a775f011f88000000000000577a37dd011f000000000007df6a77dd112f0000000001fbdf7a77df213f200000000017edd7a77ef012f000000000042002000100000000001fbdcf5e77ef223f333000000000037dffe7eff214f32000000001ded5a5e76bd112f245120000000003bddfeede00311f443320000000007f7df7edfff214f333330000000005ab5b5ed5bd112f2222300000000003fdffefef7111f3200000000000200842100200000000001dcf7ade77022f2400000000001bdfdefe7f011f1000000000000102040012000000000003cfdebf6e123f00000000001dcfdef76f114f234000000000007d7feffde315f34000000000007defeffd7211f3334000000000000dffeffda315f300000000000752def799112f22222 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r16_17 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,16),(2,29)] 0 17 25
      0x4423333333000000003deb5adef5bd112f44333333000000003def5b5ef7bd112f3000000003f7fdfaefc00014f000000003f7fdfbeffff110f43000000003ff7dfdeffc0214f33000000003fffd7defeff014f35000000001fffdf9effff215f33333000000003de7539ef3b9112f1000000001ffddfee0000214f000000001fffdfeeffff116f445000000003bfddff6fff0311f4353000000003bffdf76ffef014f33333000000003ded5b56f6bd112f4433333330000000035ef5bdaf7bd112f50000000033ffdffcc000311f445000000003bfddffcfff0311f4335000000003effdff8ffff110f32330000000035ed5bd8f6bd112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r16_25 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,16),(2,29)] 0 25 31
      0x2223000000001ffd9ffefff0215f3000000001fff8ffefffe215f3000000001fff9bfefffe215f3000000001fff9feefffe215f3333300000000397d8bee5f72111f2000000001fffcffeffff116f0000000000100040800010000000037efd7be4000323f422223000000003ffed7feffe8110f43000000003fffc7feffef110f000000000204001020400000000003dfbd6eedfbf123f224000000003effd7debffd111f2000000003fffd7eeffef110f2000000003fffd7faffef110f5000000000fffd7fe7fff015f40000000007ffd7fedbff114f0000000003ffd7feefff314f340000000000ffd7febbfd111f400000000007dd7fefdff214f4400000000003fd7febefd111f4000000000005d7feffdf214f44000000000000d7febff9111f400000000000057febffd111f00000000365246ca48d9015f444333540000000037ffdbfcfdff113f40000000003ffdbfeeff7211f3330000000039cf5bdce7bd112f442333000000003ff7dd7effff214f3300000000077fddfedfff210f333000000003daf595ed7bd112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r16_31 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,16),(2,29)] 0 31 39
      0x50000000037bfddfec000111f450000000039bfdffef000311f15000000003fbddffeee00314f2000000003bbfcffefe00311f20000000008100040800000000000037afdebe7e00323f15000000003bbfdfbefe00311f5000000000fbfdffeae00314f400000000003fdffefc00311f0000000031b5c63eb800215f433443000000003dcf5bdef700112f43000000000040942020002000000003daf4bded780122f443000000003ff7d7feffc0214f3333000000003de753def780112f5000000003b7bdffefc00310f000000003f7bdffeffe0110f34334443300000000000ddffeffb0211f3000000003dcd1bdee790112f43000000001020408002000000000002fde1f7efdf8222f34333000000003dee5bdef7a8112f4455000000002eff5ffaf800111f443000000001fff5fbefffc215f33000000001fff5ffcfffc215f3330000000038ef5b9c77bc112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r16_39 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,16),(2,29)] 0 39 59
      0x3000000000230802000002000000001dcf5bde0000122f4344111000000002fdf9f3e8000212f4000000002f6bdeb68000212f300000000108409084000100000000277b56f68000222f20000000033ffdefee000014f0000000002508420200020000000039af5adec000122f44343000000003def59def000112f000000001020408000002000000002edf9f7ef800123f4443434000000003d6f5adef400112f = true := by decide +kernel

private theorem seed16 : checkOwnerSeed 30 16 = true := by
  have h : Free.Cover 30 ([(3,16),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r16_0) (Cheap.HC.of r16_17)) (Cheap.HC.app (Cheap.HC.of r16_25) (Cheap.HC.app (Cheap.HC.of r16_31) (Cheap.HC.of r16_39)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r17_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,17),(2,29)] 0 0 24
      0x1000000003ffbdf7c0000214f000000003fffdf7dffff116f510000000037efdfbc0000113f000000003fffdfbdffff116f44433333000000007dffdf9dfff7014f33000000007fbfdfd5fffe014f3420000000003ff9fddefef211f33000000006aded7956f7b112f34343322333000000007bde97adef4b112f1000000003ffbdff40000214f000000003fffdff5ffff116f445000000007f77dff9fc00113f33335000000007effdfe9ffff210f5000000000effdff9bfff210f323000000005b5ed7a9af7b112f3000000003effdffcffff110f4000000001effdffd7fff110f4000000000effdffdbfff110f20000000003ff9ffdeffe313f30000000003ff9ffdefef111f40000000001efdffdf7ff115f23300000000007f9ffdfdef111f2411400000000001f1efdf76c211f1400000000000fdffdfb7f214f300000000001f5efdfb77113f5000000000009dffdffb0213f334400000000000bdbfdffbe213f34400000000000f9fedffaf211f4400000000000f9ffdbfaf211f35200000000000bdffdfebe213f3340000000000005ffdffbc213f00000000000cd3adae39112f230000000000039ffdffef111f3440000000000011efdfbf6212f30000000000019ffdffe7111f3333000000000000d7bdef7b112f22 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r17_24 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,17),(2,29)] 0 24 28
      0x224000000007fffd7ddffef110f3000000000fefd7fdbfff214f33000000000c004001001800000000072fb97dcbee5121f2241540000000017ffdbfd7dff114f33000000000f2201e4403c00000000050c9ca193d43125f444254000000007bf7ddfdfec0113f24000000007fff9dfdffbe310f354000000007bffdcfdfeff113f354000000007bffddf5feff113f3340000000000ffddfdfaff113f3333000000006ad694b56b4b112f33333333000000007bded6bdef7b112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r17_28 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,17),(2,29)] 0 28 38
      0x4000000007edfdffdff00110f3000000007fafdffdfa00314f33340000000007efdffddb80314f3000000004e2000251000200000000318ed798cf00122f2000000003ff7dffdffc0116f4334333000000007bdad7bdef60112f445000000007ff5dffcffc0113f4332000000003ffdd7fdfef0014f443340000000000fddffdebf0313f300000000006ddffdfdf0214f4000000000019dffdff70213f000000007bd0d4bde970112f2000000003ffedffdfff8116f1000000003fff4ffc0000115f000000003fff5ffdfffc116f2000000003fff9ffdfffe116f22442233000000007df7cffd7fc0111f24000000007dfecffd7ff8111f5000000007fff8ffdffde110f22000000005fffc7fdf7ff114f1111000000007fffcff5ffdf110f322000000003dffcffc7ffb111f3420000000005ffcffd5ffb111f20000000001ffcffdf7df110f420000000000ffcffd7bfb111f400000000007fcffdf5ff114f400000000003fcffdf6ff114f4400000000000fcffd7fbb111f1000000000003cffdf7ef114f1000000000001cffdf7f7114f10000000000000ffdffde110f0000000029a68534d0a6015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r17_38 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,17),(2,29)] 0 38 59
      0x000000003bffdffc0000311f3300000000001098c000002000000003bce473c0000122f000000004461086000002000000001b9ed79d0000122f40000000004210a4000002000000006bdad5bd8000122f40000000004290840000020000000073d6d6bdc000122f3140000000001040820400020000000072fb97dca000121f455000000003cffdffde000313f42000000003dfbdffdf000215f3000000006dffddfdf000014f43400000000242108501000200000000485ad5a52000122f5000000001effdffd0000313f420000000076ff9ffdf800211f55000000003effdfede800313f4000000000421084010002000000005a5e97ada800122f55000000006b7fdffc8000311f25000000007f6fdffddc00010f25000000007b77dffcfc00311f111125000000003b7fdffcfc00311f200000000037fdffdec00314f400000000007fdffcf800311f0000000067654cfca800215f444334000000007b9ed7bdee00112f = true := by decide +kernel

private theorem seed17 : checkOwnerSeed 30 17 = true := by
  have h : Free.Cover 30 ([(3,17),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r17_0) (Cheap.HC.of r17_24)) (Cheap.HC.app (Cheap.HC.of r17_28) (Cheap.HC.of r17_38))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r18_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,18),(2,29)] 0 0 21
      0x342500000000ff3fdfebfe00114f2000000007fff5febfffc215f25300000000ff7fddebfffd114f50000000037ffdfeaffff110f2232200000000eb3f59eacfd6111f4432000000007fff5ff3fffc215f33333300000000f7bd4f73deb7112f2433333320000000037bdcf7adef7112f244344000000000fff5ffbbfdc211f335000000000fdfdfebbfff214f5000000000dffdffabfff210f33330000000005bd4f6a9eb7112f433320000000007dfdfbbdfff214f330000000007bdcf3bdef7112f40000000003dfdffbefff115f400000000008401084210200000000017adef3b5e8322f30000000001ffddfbf7bf014f300000000017eddfbf7ef113f40000000000dfdffbfbff115f223300000000001fdbfbff7f014f3200000000000fdff9ff7f014f3330000000000005ffbff7d213f00000000001dcb79de75112f230000000000075ffbffdc211f333340000000000075ffbff9f211f30000000000054f7bde97112f333333000000000001cf7bdee7112f3333000000000001cf7bdef7112f222 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r18_21 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,18),(2,29)] 0 21 30
      0x44433333300000000f79dcf7bcef7112f4300000000ffbfd7fbfa00314f43400000000ffffd3fbffef110f3333300000000f7bdc37bdef5112f2223333300000000f7bdcb7bdef7112f442233400000000ffffddf3fffb110f33300000000e7bdcd73def7112f500000000bbffdefa0000311f25300000000ffd7defbf7c0111f2300000000f7ff5efbffdc114f33340000000000005efbf7fd111f00000000008000400020000000000bd775ebbaf5d124f400000000fdffdf7bffff110f44343221300000000fdfbdbbb7ff7114f33000000003fdfdfbaffff214f333130000000000005fbb7ff5114f00000000f5bdcb3adef5112f400000000fdffdfdbf000210f43333340000000007ff5fdbdfdf211f3300000000f5bdcf5adef7112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r18_30 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,18),(2,29)] 0 30 39
      0x444434300000000f5bdcf7ade00112f35500000000bfdfcffbef00313f00000000804208c02100200000000779dc73bde00122f433200000000ffefdbfbfb80314f200000000ffefdfdbfb80314f3000000000a0a00810500200000000b5a5cb5ada80122f343433300000000f7b5cf7bdec0112f444343000000007ffbddfbffe0215f333300000000f6b9cd7b5ee0112f400000000fdfddffbfff0110f300000000fdfedffbfff8110f2243300000000efef5ffbff80111f433400000000ffff5fdbffbc310f4333300000000b6ad4f5b56f4112f2455000000007fef9ffbdf80113f34400000000ffff9bfbffbe310f33420000000001ff1ffbf7de211f440000000000379ffbfefc213f3300000000f7ad8b7bd6f4112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r18_39 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,18),(2,29)] 0 39 59
      0x33000000000c2200800000200000000739dcf780000122f3100000000004018800000200000000b7bdc77a0000122f200000000dfefdff90000014f00000000084210800000200000000d7adcf7b0000122f00000000084210800000200000000e7bdcf7b8000122f00000000004210800000200000000f7bdcf7bc000122f43443300000000f3bdcf7bc000112f00000000284250902000200000000d5bd8f6bd000122f3000000007effd7f80000111f100000000eeffd7fb8000111f111111500000000faffddfbf800014f5000000007effdf79f800114f0000000008421080200030000000036bdcf7ad800222f250000000002ffdffae800311f40000000000ffdffaf000311f000000006ee60df8c000215f443434400000000f73dcf7b9c00112f = true := by decide +kernel

private theorem seed18 : checkOwnerSeed 30 18 = true := by
  have h : Free.Cover 30 ([(3,18),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r18_0) (Cheap.HC.of r18_21)) (Cheap.HC.app (Cheap.HC.of r18_30) (Cheap.HC.of r18_39))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r19_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,19),(2,29)] 0 0 21
      0x33500000001ffdbdfe7ffe0113f333300000001ef7bdee7bdef112f443332200000000ef7bdef3bdef112f4343230000000004200101080820000000073df9ef4f7e6321f5000000007bffcff5ffff210f33330000000000bfdff5fbfe214f2330000000000079ff5ffcf111f22000000006f738ef5b9c7112f333333000000000077dff6fdff114f2000000002f7bdef6bdef112f24000000000bffdff7bfff110f33420000000007bf9ff7dffe214f30000000007ffddf7dffe315f33333000000000007dff7dfde214f30000000000001ff7dffe315f0000000007799cf79cce112f2233333300000000007bdef7b9ef112f23300000000003fcff7fefe214f34200000000003edfb7febf211f300000000003fdfd7fefe214f300000000003fdfe7fefd014f200000000003fdff7befe214f33000000000003dff7feee214f3000000000001dff7fef6214f00000000003bce87bce7112f22223000000000001dff7fff3114f000000000000dff7fffb114f120000000000005fb7fff5014f11140000000000005ef7ffdd014f30000000000005eb6bf59114f0000000000001ff7fffe115f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r19_21 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,19),(2,29)] 0 21 30
      0x333333300000001ef7bcef7bdef112f11500000000fdfbd7e00000113f00000000ffffd7f7ffff116f424223300000001dfff5bf7ff7c114f3200000001fbffdbd7ffff210f540000000077ffdbf5fdff113f333300000001ab7b5ad5bdaf112f34300000001ffb7ddf7ffc0214f3433333300000001ef739cf7b9cf112f300000000ffffdef7ffff116f400000001fbffdf77ffff110f343333300000001ef7bdeb7bdef112f444200000001fbf7dfd7ffc0210f435000000001bffdfd77fff210f333300000001ee73ded739ef112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r19_30 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,19),(2,29)] 0 30 39
      0x00000001bfbfdff60000313f300000001ff3fdff7fc00214f335500000001bfbfdfd7ee00313f3300000001af3bded7bc00112f4444300000001efdfddf7ff00014f44300000001ef5b9cf7bd00112f243300000001ffaddff7ff80214f333300000001ef69def7bc80112f4500000001ff77dff3fc00113f44433300000001ef71def7bcc0112f200000000fffbdff7ffe0116f22133000000017efddbf7efd0113f200000000fffedff7fff8116f400000001fbff5ff7fffc110f42223500000001e7ff9ff58000111f30000000177ff9ff7c000113f2233500000001f77f9ff5fc00111f35000000017fbf9ff7de00113f300000001ffdf9ff7f700114f44333434000000017fff8ff7fdfe014f43400000001ffff9df7ffbe310f400000001ffff9ef7ffbe310f44300000001fbff9fd7fffe210f3200000001ff7f9fe7fffc014f54200000000dffe9ff3ffbe211f3000000007fbf9ff5fffe214f335000000000bff9ff7bffe210f30000000007bf9ff7dffe214f33333333334320 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r19_39 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,19),(2,29)] 0 39 59
      0x4441400000000ed7bdef00000112f5000000012fffdff40000313f4330000000000200c0000002000000016f5bd2f40000122f431400000001af7bdef60000112f5215500000000cf7bcef00000212f00000000dfffdff70000116f100000001efefdff78000114f444444400000001e67bdef70000112f300000001f3ffdff7c000110f3333400000001e37bdef3a000112f2500000001b5ffdff7c000314f500000001f9ffdef7e000114f200000000108401004000000000001ed3bdef7b000322f212200000001bdff9ff7e000314f1500000001fdffde77f000114f22550000000001ffdff6d000311f00000000f09e9e53d000215f4445500000001beefdff7e800313f4200000001febfd7f7f800214f444300000001ae6bd6d7b000112f344300000000040008020000200000001eb7bd6f5bc00122f = true := by decide +kernel

private theorem seed19 : checkOwnerSeed 30 19 = true := by
  have h : Free.Cover 30 ([(3,19),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r19_0) (Cheap.HC.of r19_21)) (Cheap.HC.app (Cheap.HC.of r19_30) (Cheap.HC.of r19_39))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r20_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,20),(2,29)] 0 0 18
      0x24443450000000037ff5feefffc210f33333300000000007fdfeefdf7111f333000000001ee31dee719e112f333324000000001ffddf6f7f7f211f322000000001ef79d6f7bde112f33000000000ffddfefbf7f111f34332300000000077fcfefdffd214f3333000000000001dfefdff7213f30000000006b78def5bd6112f433333330000000002f79def6bde112f22400000000001fdfeffc00213f3334400000000007ddbeffd7f211f3300000000007fdeeffdfd214f200000000007bdfef7dff014f4400000000005fdfefddf7213f3300000000001fdfeffd7d214f44000000000005dfeffd5f211f40000000000005feffd7d211f300000000003698ef595c112f200000000003fdfeffefd115f4000000000019dfefff60211f400000000001ddf6fff7f211f1110000000000001fefff7e211f00000000001bdf6dff36114f0000000000084200842030000000000059def7b90222f300000000000fcfefffbd214f11111300000000000dceeee737114f333332000000000007dfeffedd214f30000000000059def7ade112f223000000000000dfefff7b111f22 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r20_18 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,20),(2,29)] 0 18 26
      0x400000003f7ffddefffff110f433400000003ffff5eefffbc310f45400000003fdffdaefff7f113f333400000000000fdeefffb7213f340000000000005eefff7d113f300000003def718ef7b9c112f433200000003bfff5f6ffffc110f433333300000003def71d6f7b9e112f3434435400000003ffdfdbaffff7213f5300000003ff7fddafffdf113f33333340000000000005faffdfd111f300000003dce799ae73cc112f4343333333300000003dee79dcf73de112f243343333300000000def79deb7bde112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r20_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,20),(2,29)] 0 26 32
      0x500000001bfff5fe00000313f2442424245500000003fb7f5feefc00311f300000003ffbf5fefee00114f44300000003fff75fefefc0114f442500000002fffe5fefbff8113f300000003ff7f1feffffc214f300000003ff7f4feffffc214f3400000003bfff57efeffc313f3400000003dfff5befff7c014f44343300000001ff7f5fe7fffc214f200000000ffff5febfbfc314f3334000000000fff5fefbfbc310f33333333333320323200000003ffff8fefffbe310f3333300000003def78def7bd6112f22333300000002fdfbc7efdfbf113f222333334000000000000d7efff7b211f300000003def795ef7bda112f12500000001dfffdbef0000110f232400000001ffff5beffff4110f400000003ffffcbefffdf010f333330000000297df4befa5f7114f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r20_32 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,20),(2,29)] 0 32 40
      0x200000003df7fdfef0000214f433400000003bf7ddfefec00313f4300000003ff7fdf6ffc00214f4300000002de759d6f7800112f300000003ff3fdfeffc00214f3400000003ffbf5fefee00014f3300000003dfbfdbeffe00014f4300000000030002018000200000003dc3719ee3a00122f00000001ffdfdfe00000214f00000001ffdfdfefff00116f43500000002efefdfef8000314f3434433300000001cee79ce77b80112f400000003f7f7dfefffc0110f400000003f7fbdfefffe0110f42343433400000003fffddeefffb0310f300000003ff7ddfcffff0214f4000000003ffddfeeff70211f333000000019cf59cce7bd0112f00000003bffedfee0000313f2333433400000003bffedfcfeff8313f333000000039ef699cf7bd8112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r20_40 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,20),(2,29)] 0 40 49
      0x43113300000002def59de80000112f3000000023fffdfec0000314f334343000000027fffdfcc0000314f000000031ef79dcc0000112f43143000000039ef79dee0000112f334300000003def79def0000112f3200000002eeffdfef8000314f434400000003cef79def0000112f4200000002f6ffdfefc000314f4200000002f7fbdfefc000314f33400000003d6f39def4000112f500000001bbffdfe00000313f500000003dbffdfee0000111f4500000003fb7fdfeee000311f200000003f3bfdfefe000210f341200000003fbff9feee000311f200000003fbffcfeee000311f200000002fbffd7efe000314f434300000001000104800000100000000cb3202678000222f300000002ddffdfef0000314f3300000000050040028000200000003d8f79ded7000122f34000000002008c0000000200000003def71def7800122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r20_49 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,20),(2,29)] 0 49 59
      0x100000000dfffdfe00000314f4133200000001fbffcfe00000311f400000001deb78de00000112f = true := by decide +kernel

private theorem seed20 : checkOwnerSeed 30 20 = true := by
  have h : Free.Cover 30 ([(3,20),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r20_0) (Cheap.HC.app (Cheap.HC.of r20_18) (Cheap.HC.of r20_26))) (Cheap.HC.app (Cheap.HC.of r20_32) (Cheap.HC.app (Cheap.HC.of r20_40) (Cheap.HC.of r20_49)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r21_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,21),(2,29)] 0 0 14
      0x440000000006ffdfdfc800313f350000000007b7dfdfdfc0213f430000000004004003001820000000003ff97dcdfe7321f3330000000007fbdfdf5fff014f330000000000ffdfdfdbfb214f300000000001fdfdfdf7b214f30000000000004003001810000000000009fdcdfe3321f30000000004e653de5339112f240000000000fbdfdff7e0214f30000000001fbdfdff6ff111f410000000000dfdfdffb00314f410000000000f7dfdefbc0310f0000000000fbdfdffbe0314f0000000000fddfdffbf0314f10000000000fedfdfdbf8014f4420000000000ffcfdff3ff013f30000000000ffd7dffaff014f130000000000ffdddffbbf014f11111120000000000efdfddfbff014f20000000000f7dfdefbff014f110000000000100040810200000000000efdf9f5afd322f120000000000ffcfdff3ff013f00000000000401084010100000000007bded7b9ef021f100000000003fdddffaff013f100000000000fdfdffbbf314f1000000000007df9ffbdf013f1000000000003df5ffbef014f11000000000000dfd7fbfb013f30000000000005fcffbfd014f0000000000001fdffbfe015f00333333300000000006f5bdef5bd112f200000000003fdfdffefb115f300000000001fdfdfff6f114f300000000000fdfdfffaf114f3000000000007dfdfffdb115f2000000000003dfdfffeb115f4000000000001cfdffef7211f20000000000015fdfbff7013f1000000000001dbdfff77014f40000000000001fdffef6211f000000000001cfdfbf76113f240000000000004fdffff9214f200000000000057dfbffd011f1210000000000001bdff77d014f40000000000001fdffff8214f0000000000004fdfbf7c113f30000000000001fdffefe111f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r21_14 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,21),(2,29)] 0 14 22
      0x5000000033fffdfcc0000313f4100000003deffdfcf0000214f4333200000003efffdf8fffff210f3333000000031def5b8ef7bd112f4434332300000001feffcfd7fffb214f3524000000017ffbded7feff211f5200000000ffefdfd3fffb113f35000000000bffdfd7bfff110f333000000000001dfd7fff6114f300000001b56f4ad2b7b5112f4500000000ffb7dfdbffc0213f500000000efffcfdbffff210f32200000000fbf7cfdbbf7e113f444323000000007eff5fddfff8214f35000000006fffdf5dffff210f5000000006fffdfd5ffff210f330000000001efdfddf7ff114f22000000002def5b54f7bd112f434435000000002fffdbdeffff210f3400000000007ddfdefdff113f300000000003fdfdefef7111f23000000003de95bdef4bd112f5000000001bbfdfdf6000213f5000000001dffdfdf6000313f4000000001ffbdfdf6fe0313f53000000001fbedfdf7fe8213f53000000001fbfcfdf7fef213f53000000001fbfdfd77fef213f52000000001fbfdfde7fef213f32220000000019facfd67eb3111f5000000000fbbdfdfbfe0213f3000000000ffbdfdfbeff111f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r21_22 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,21),(2,29)] 0 22 26
      0x3444200000007fefedddffff8214f5400000007fbff5ddffefc113f3340000000001ffdddff6ff113f333300000007bde659def33d112f400000007bfffdede0000313f500000007b7ffdedfc000313f300000006fdffdedff000314f42300000006ffdfdedffb00314f3345400000007fdffcedfff7f113f3300000007dfffdadfff7f014f354000000003fbfdedeffef213f3320000000002ffdedfeffb214f33000000000007dedfffdf114f340000000000005edffffc315f00000005b54f0adaa795112f00000007bfffdf5e0000313f34500000007feefdf5fff80113f3333333300000007bdaf5b5ed7ad112f4500000007bbffdf9e0000311f4400000007ff7fdf9ffc00113f00000007ffbfdf9ffe00213f45300000007bfff5f9feffc313f500000003ffffcf9fffff215f313400000007fcffdb9ffff3114f5300000007ff7fdd9fffdf113f52000000007f7fdf9dffdf113f3000000003fffdf9efbff314f333333340000000000001f9ffdfe111f00000003b92f499c97a4112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r21_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,21),(2,29)] 0 26 31
      0x00000005ffff9fd00000114f445500000007bdff9fdfe000313f324000000077ff79fdfdfc0113f200000003fffb9fdfffe0215f3400000005fffd9fdff7f0114f400000007fffe9fdfffb8310f335400000007bfff9edfeffe313f333420000000000fb9fdffafe211f33200000000001f9fdfff7a214f340000000000001fdfffec213f00000005b5e01adaf03c112f24500000007dbffcfdfe000113f3243200000003ffff4fdffffc215f00000002040800004081300000005fbf7cbdfbf7e222f200000007ffffcddfffdf110f54000000005fffcfddf7ff113f3000000003fffcfdefbff314f333333340000000000000fdffefe211f00000003b92f49dc97a4112f444335400000007efffc7dffbff113f333333300000007bd6f43deb7b5112f4300000006bfffdbde0000314f500000007f77fdbdfc000111f200000006fdffdbdff000314f444200000007efffdadfffff210f200000000ffffdbdbfff7110f3333340000000000005bdffefd211f00000005b5af5adad7ad112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r21_31 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,21),(2,29)] 0 31 34
      0x3444300000007fefd5fdffff0214f300000007fefdd7dffff0214f3333300000007bced53de77b0112f422400000000006000100000100000007bf9edfce0000323f42223500000007f9fedfdef000311f300000006fefedfdff800314f300000007ff7edfdfdc00114f4300000007ffdedfdfdf00114f44300000007fffadfdfdfe0114f400000007fffcdfdfffb0310f43400000007bffe9fdfeff8313f3400000007bffecfdfeff8313f45400000007bffedbdfeff8313f400000007fffedddfffb8310f00000000040000080040000000007fbfeded7ffb8320f4400000007fffedf9fffb8310f4300000001fefedfd7fff8214f00000000489002408910200000000b76edd9b76e8322f54000000007fbedfddffe8213f000000000408100040803000000003bf6cfdebf78222f5000000000ffedfdf7ff8210f3000000000efedfdfbff8214f4440000000003fadfdfeef8211f40000000001fedfdff7b8310f44400000000003adfdffef8211f400000000001edfdfff68213f344000000000002dfdffed8211f3320300000005efff5fd00000111f5000000067fff5fdc0000113f2300000003dfff5fdf0000114f44443400000007ffff4fdfffbc310f3400000007bfff57dffefc014f343200000007fdff5f9ffff4014f34333333300000005146f428a37b0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r21_34 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,21),(2,29)] 0 34 39
      0x243300000007ffbfd7dffe00213f3443000000004b0010058000200000005b42f42da3600122f4300000006bfdfdfde0000314f300000006efdfdfdf8000314f300000003f7dfdfdfc000215f300000006fddfdfdff000314f3400000006ff5fdfdff800314f3400000007bfdf9fdfef00313f5500000007bfdfcfdfef00313f3200000006ffdfdbdffb00314f5200000007fbdfdedeff00311f500000001ff9fdfd7ff00213f35000000003bdfdfdeff00311f3300000001001080800800200000004a54f0a52a700122f300000006bfefdfde0000314f500000007ff6fdfddfc00114f4334000000077fefcfdffd80014f33300000000020200010900200000007bd694bdeb480122f00000007bff7dfde0000313f343300000003fff3dfdfffc0215f200000007eff5dfdfffc0210f400000007fff75fdfff80310f433333300000007bda15bded480112f223423300000006fefbdfdff800314f3500000007fbebdfdeff80311f3400000007fffbd7dfffa0310f4300000007fefbdedfffe0214f300000007fdfbdf9fffe0014f3500000000effbdfdbffe0210f33330000000514eb528a77a0112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r21_39 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,21),(2,29)] 0 39 44
      0x2100000001004210840000300000006f6bdcf5bc000122f2200000007b7bfdfdfc000314f2200000007f3fddfdec000311f00000004001000408000000000003f7eedf9f4000323f300000007b7ffdedfc000314f500000007b7ffdf9fc000314f2500000001b7ffdfd7c000314f550000000003ffdfde8000311f00000006f43cde878000215f500000005fbffddd00000113f433500000007fbffdbdee000311f44000000004a2050050000200000005b14f0adaa000122f300000003fdffdf800000114f4200000007b9ffdfdfe000313f334300000006fdffdddff000314f5000000007dbfdfddf000213f300000003b9ef59dcf000112f300000002feffdfc00000314f3100000007faffdf5fe000113f3300000006feffdddff800314f5000000007efbdfddf800211f340000000000108c000800200000003b8ef51dc7000122f500000005ff7fdbd00000111f24333200000006ff7f5fdff800314f4300000007f77fdedffc00014f43300000005b56f5adaf400112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r21_44 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,21),(2,29)] 0 44 49
      0x00000006bfffdfd80000314f00000006efffdfd80000314f300000006feffdfd80000214f1200000006fbfbdfd80000311f14434300000006ace953500000112f3000000063fffdfdc0000314f2000000067f7fdfdc0000314f2000000067fdfdfdc0000314f321000000077ffd8fdc0000114f000000077fffcfdc0000014f300000004061002000000200000003394f09dc0000122f200000006bfffdfd80000114f5000000073bffdfdc0000311f22100000007bffddfde0000114f00000007bfff9fde0000314f112200000007bfffdf9e0000314f0000000419fd831e0000215f000000079fffdfde0000313f300000007deffdfdf0000014f31130000000000098c0000002000000079ce053de0000122f500000007abffdfde0000311f500000007ef7fdfcf8000014f43200000006efffcfdf8000314f00000007efffd7df8000210f3300000001031200818000200000006ac6943560000122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r21_49 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,21),(2,29)] 0 49 59
      0x500000003bdffdfc00000313f13100000003fbffd7c00000311f00000000412044000000200000003bccf13c00000122f00000004ffffdfd00000314f444143200000004fff7dfd00000314f1343500000005bfffdf500000313f00000004ad861b500000112f = true := by decide +kernel

private theorem seed21 : checkOwnerSeed 30 21 = true := by
  have h : Free.Cover 30 ([(3,21),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r21_0) (Cheap.HC.of r21_14)) (Cheap.HC.app (Cheap.HC.of r21_22) (Cheap.HC.of r21_26))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r21_31) (Cheap.HC.of r21_34)) (Cheap.HC.app (Cheap.HC.of r21_39) (Cheap.HC.app (Cheap.HC.of r21_44) (Cheap.HC.of r21_49))))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H2_R1.H2 := by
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
