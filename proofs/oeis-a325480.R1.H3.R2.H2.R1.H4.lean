import OMAReductions.R_oeis_a325480_R1_H3_R2_H2_R1

-- Credit: @mjkang-estrella
/-!
Width 30, seeds 37 through 58. At each node the search tries the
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
private theorem r37_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,37),(2,29)] 0 0 15
      0x433000000000001182010002000000000bdec79daf00122f43220000000003df9ffedf00311f320000000007dfdbffdb00314f20000000007dfdf7fcf00313f40000000007dfdfefdf00213f30000000007dfdff7db00314f440000000003de9325cf00112f30000000003df5fffef00313f31110000000003dfdf7fef00313f4440000000003de5039ef00112f450000000001dbdfffe700313f140000000001dfdffbf700014f330000000001dfdfff7300314f4000000000001c800100020000000000da17b16500122f40000000000d7dffffb00314f0000000000dddffffb00314f320000000000dfdfbfeb00313f400000000001fdffffa00314f000000000001102310002000000000054c79caa00122f100000000005bdfeffd00213f444200000000005fddfefd00311f1113100000000005fdfef7d00213f00000000005fdfffed00313f00000000005ad03d6d00112f414400000000001f9f7efc00113f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r37_15 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,37),(2,29)] 0 15 19
      0x4445500000000bfd7dffbef00313f33300000000ffdfdfbbfb00314f4442000000007b56d7b9ab00112f2323000000003f5fdffdec00314f3225000000003fdbdffdef00314f21000000002108420084003000000005ed79ded7b00022f55000000007bdfdff4ff00311f45000000006fdf5ff9ff00011f22000000004f0bd9e17b00215f34343000000003fdbdffefb00314f442000000003fdf9ffefb00314f445000000003fdfdff6ef00313f000000003fdfdffaff00014f33000000001fdfdffe7b00314f340000000022da17b06d00112f55000000000bdfdffe0000311f55100000000174fdfbf7c00313f55000000001b9fdffe7e00311f5000000001fcfdfff6f00314f5000000001fdbdfff6f00314f11155000000001bdfdff67f00311f25000000001fdfdffd6f00314f4000000000f0bd9e17b00215f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r37_19 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,37),(2,29)] 0 19 25
      0x334344300000037ffdedeffdf00014f3444420000002f7adad6bd6d00112f33310000001fff9fdf6ffe00213f4320000001fffdfd77bff00214f4410000000007dfdf7fdb00314f240000000f7b8ed73dc700112f30000000effdfdfb80000314f33444220000000ffbdfdf3eff00311f34000000067bded33def00112f3435500000007bfcfdfdfef00313f433430000000007dfdfdfdb00314f450000000001dfdfdfe700313f000000077b8ed79dc700112f333200000003ff9fdfeffe00214f00000003ffcfdfefff00114f21122000000007fdfdfedff00114f2200000002cf0bd9e17b00215f400000001bfdfdef60000211f3432300000000ffdfcff7fb00314f5200000001bfdfdbf7ef00313f500000001ffdfdfc7ff00213f3000000001fdfdff77b00314f300000000039fdff7ef00114f200000001840008c200002000000003adac3156d00122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r37_25 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,37),(2,29)] 0 25 28
      0x333325000001bffbdfd7efe000213f344000001efffcfd7ffff00310f23000001bfffd7d7feff00014f44413000000007fdfd6fdf700211f240000000003dfd7ffef00313f24000001af5b06d7ad8300112f33440000005ffbdfdb000000311f344000000f3ffdfdac00000211f5000000bbffdfdbe00000213f44000000bdffdfdbe00000213f44000000faffdfdaf80000211f44000000fb7fdfdafc0000211f3000000ffdfdfdbfb0000214f43000000ffff5fdbfbfc00214f411333000000f7ef9f9b7efc00212f230000007fffcfdbfdff00014f45000000bfffd7dbefff00213f443000000ffbfdddbffef00313f2000000efffdedbffff00310f44130000007fdfcf5bfdff00114f4000000efffdf9bffff00310f2000000efffdfcbffff00310f423000000fbffdfd2fff700211f40000007dffdfd9ffff00110f43320000001effdfdb7bfb00314f530000000fbfdfdbbfef00313f400000001ffdfdbefff00110f22300000000075fdbffdf00111f222300000000001fdbffde00111f000000004f0000279000212f333350000007ff7dfddff8000210f40000007fbbdfddffe000313f3230000003fffd7ddfeff00014f440000006fffdf5dffff00310f40000006fffdfd5ffff00310f40000003effdfdcffff00110f35300000000fbdfddfbfe00113f222200000069735654b9ab00112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r37_28 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,37),(2,29)] 0 28 33
      0x33000007d7ffdedf000000114f3345000007bfbfdedfee0000213f332000003f7ffdecfffdf00114f33444000005cf3bdec79def00112f4000003fbffdf40000000211f333000007dbffdf5f000000114f3324000007fbbfdf5efe0000211f323000007bffbdf5fefe000213f2000007bffddf5ffff000110f45000007feffdd5fffbf00113f45000007bfffde5fefff00213f2000007ffffdf1ffffe00215f32000003fbffdf4fffef00114f443200000006ffdf5fdffb00314f3500000001bfdf5ff7ef00313f33000000003fdf5ffefb00314f0000000003df5fffef00313f500000000001f5fffbe00113f0000014f29dc0794ee00112f33333333333433000000fdffdf9bfff700114f4423200000001f7df9ff5ff00111f43000005264bde9325ef00112f3333333342000003efffddcfffff00310f34400000077ffdfcdffff00110f400000037ffdfceffff00110f44450000000007dfcfffd700113f344000001e9798cc4bcc600112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r37_33 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,37),(2,29)] 0 33 36
      0x1000003fbffd7c0000000211f33333325000007effdd7dffbf000113f45000007bfff97dfeffe00213f45000007efffc7dffbff00113f45000007efffd5dfffbf00014f332000001feffd7d7fffb00314f4500000003ffd7dfebff00113f4450000000007d7dfefdf00213f444000001af5984d7acc600112f3333335000007fffedbdfffb800210f345000007f7ffcbdffdff00113f345000007f7ffdb5ffdff00113f3444430000000007dbdfffdb00314f44500000000005bdfffed00313f000004ef728a57b94500112f3333333335000007ffffd9dfffbf00210f334450000007bffddddfeff00113f320000003effdddefffb00314f50000001fffdddf7bff00214f335000000001fdddffe7f00113f44000005e07ad8d03d6d00112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r37_36 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,37),(2,29)] 0 36 46
      0x33000007fbdfdfdeff0000111f333324000007fbeedfdeff8000211f32000006ffefdbdffb8000214f33334000005ef6adad7bd0000112f4000007fff7dfdfff8000110f223000007effbdfdf000000114f35000007fff9dfdfffa000210f5000007fffbdddfffa000210f33444000001ef79dcd7bce000112f3333334450000000001dfdfefe000213f000005ef79ded7bde000112f34000006effedfdf800000114f4000007fbfedfdee00000211f3000006fdfedfdff00000214f333344550000000fbedfdfbfe800313f44000005e97aded4bde800112f23225000007fff75fdfff8000210f334000007ffff5f5fffbc00210f34500000000ff5fdfebfc00213f43000004ef735e57b9ec00112f3333250000077ffe9fdfdff800113f35000006ffff9bdffbfe00214f33432000000001f9fdfff7a00314f34000005ef7a9ad7bd6c00112f3323333233333000007fbffcf5fffef00014f5000007ffffcf9fffdf00110f35000001dfffcfd7f7ff00113f420000001fffcfdf7ffe00215f345500000000bfcfdffbef00313f340000046663ce1331ef00112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r37_46 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,37),(2,29)] 0 46 59
      0x111000003fdffdf80000000014f000003f7efdf80000000113f3000005fbffdfd0000000111f333114000006fbffdbd8000000211f33000004ef7adad0000000112f24000003bbffdfc0000000211f33312000007bbfddfde000000211f000007bfff9fde000000213f000007bfffcfde000000213f4000007bbffddde000000211f33000001af798cd6000000112f0000000040810200000020000079fbf5edc000000123f0000079fffdfdf000000114f33000007ebffdfde800000111f33000007f3ffdfdec00000111f4444440000002b7bded6a00000211f000007fbffdfdee00000111f2000006fdffdfdff00000115f24000005faffdfd0000000211f000006feffdfd8000000214f0000077effdfdc000000114f3000007deffdfdf000000114f33000007faffdfdfe00000114f44000007f8ffdfdef00000211f2000006fe7fdfdff80000214f42000007fabfdfdef80000211f33000006feefdfdff80000214f3000006fef7dfdff80000214f32000003fefddfdff80000315f3000006fefedfdff80000214f32000003feff5fdfe80000014f3000006feff9fdff80000214f3000006feffcfdff80000214f35000007beffd7dfe80000213f3000006feffdbdff80000214f000000028001c00000002000007fc7fdc1ff80000123f33000006feffdf5ff80000214f3000006feffdf9ff80000214f000003feffdfcff80000314f44000001faffdfd6f80000211f3440000007affdfdcf80000211f43343320344000000006fdf5ff80000011f000006ff7fdfdff80000115f34000007afbfdfdf800000213f3322000007fbbf5fdefe0000211f42000007fbbfd7defe0000211f3344000005ef3b56d7bc0000112f = true := by decide +kernel

private theorem seed37 : checkOwnerSeed 30 37 = true := by
  have h : Free.Cover 30 ([(3,37),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r37_0) (Cheap.HC.of r37_15)) (Cheap.HC.app (Cheap.HC.of r37_19) (Cheap.HC.of r37_25))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r37_28) (Cheap.HC.of r37_33)) (Cheap.HC.app (Cheap.HC.of r37_36) (Cheap.HC.of r37_46)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r38_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,38),(2,29)] 0 0 19
      0x445200000000fbbfcffafe00311f3300000000f7bdcf7bde00112f4343000000007fbfcffdfc00014f43000000007fbfdfddfa00314f340000000037bdcf59de00112f435000000003f9fdffeee00313f5000000003bafdffefe00311f3000000003fbbdffefa00314f32000000003fbfdefefa00314f5000000003fbfdfdeee00313f5000000003fbfdffaee00313f2000000003fbfdffc7e00210f0000000003bfdffeee00313f0000000001bfdffef600311f40000000013800248c0001000000002009dc902400222f3000000001fbfdfdf7e00114f4000000000fbddfffbe00014f432000000000fbfdfbfba00314f4440000000007bdcf339e00112f320000000007bfdfdfda00314f00000000000a0084040020000000007b5cf5bda00122f0000000000008102040020000000003bf5efdea00123f3411220000000001afdfbf7600012f440000000001bdce3bd600112f10000000000bfdff7fa00115f3200000000003fddffec00011f3000000000008148024002000000000035c97bd800122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r38_19 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,38),(2,29)] 0 19 28
      0x333433333000001feffbfd7f00000214f33333333343000001ffbf9fd7ffee00313f330000017fffafd7fdfe00014f4000001efffb7d7fffe00310f343000001efffbdd7ffbe00014f44000001efffbf57fffe00310f44440000007bffbfd5fffe00110f530000003fefbfd6fffa00113f30000001fbfbfd77ffe00114f35300000007bfbfd7dfee00313f24253000000007ebfd7fdbe00111f3232230000000001bfd7fef600311f24202000000ffffbfdbfffc00116f33333434440000005ef73dcd7b9e00112f20000003fffbfdefffc00116f3300000000002fdf7ff800111f0000001fffbfdf7ffc00116f30000000fffbfdf9ffe00114f3330000000007bfdfdfda00314f00000000080250040000200000006f7bd8f5bde00122f00000000200081020400200000003dfbf5eedfa00123f300000001bfbfdff60000214f300000001febfdff7f800214f4300000001ffbf9ff7f600014f3400000001ffbfdfd7fe00214f33000000001fbfdff77a00314f400000000b6bd8f535e00112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r38_28 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,38),(2,29)] 0 28 37
      0x100000000002fdfdffc00214f000007ffffafdffffc00116f3333450000077fff37dfdffc00213f45000007efff97dffbfe00113f33000007dfffb3dfff7e00014f33444350000000003b7dffbee00113f5000000000037dfffec00313f000003def711cf7b8c00112f000000000002108620003000000000039cf79dc00222f000007ffffbbdffffc00116f100000000003ddfff7c00210f000007ffffbddffffc00116f333333343000003def7bccf7bde00112f3333330000077fffaf5ffdfe00014f3433430000000001bf5ffff200314f000003def7ad4f7bd600112f3344000007f5ffbf9df00000211f33345000007ff7fbd9fffde00113f350000003fffbf9edffe00213f433000000007fbf9ffdf600114f4000003dcf3bd8e79de00112f32000001ffffbfcff7fe00115f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r38_37 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,38),(2,29)] 0 37 59
      0x3000003f7ffbfc0000000111f2230000057fffbfdc000000115f4000005afffbfde000000214f2000005bfdfbfde000000214f4000007bfff9f5e000000113f000007afdfbf5e000000113f222224000006f5ffbfd8000000211f33000005f9ffbfdfe00000214f3240000077defbfdfd00000213f32000005fdfbbfdff00000214f42000007f5ffbdddf00000211f440000077dffbf5fd00000213f3340000000dffbfdf700000310f000002d8e3bd4d700000112f33000004feffbfd8000000214f3344000007f6fdbfddf80000211f332000005feffbf5ff00000214f33000002def5bd4f780000112f2223000007ffefbfdfff0000110f222235000007ffedbfdfff0000210f35000007fffd3fdfff7000210f33300000001fdbfdff7f000214f45000000000dbfdfff3000210f4000003dee53dcf739000112f3000007fffebfdfff7800110f22325000007ffef3fdfff0000210f33350000003fff3fdef7fc00214f33200000000ff3fdff7f800314f34000003dce73dce73dc00112f333323000005ffef9fdff78000214f3225000007eeff1fddfffc00310f333000007f7ff9edfffde00014f334443000001dee71ccf739e00112f = true := by decide +kernel

private theorem seed38 : checkOwnerSeed 30 38 = true := by
  have h : Free.Cover 30 ([(3,38),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r38_0) (Cheap.HC.of r38_19)) (Cheap.HC.app (Cheap.HC.of r38_28) (Cheap.HC.of r38_37))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r39_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,39),(2,29)] 0 0 18
      0x255000000003e7fdffde800314f52000000007b5fdffcfc00311f221252000000003f7fdfddec00314f000000001004010840000000000006f7bdee5bc00322f5000000007f77dff9fc00014f222000000005e53cbc87800215f44444000000002f7bdef6bc00112f433000000001f7f9fff7400014f333000000000008008004002000000000f739e773800122f5000000000f3fdfffac00313f4443500000000077fdfff8c00313f000000000f39def79c00112f4414111111200000000077bdfdfdc00010f44441000000000705135e0800110f433400000000037fdfff6c00313f300000000027bdef72c00112f4200000000017fd7ffe400313f13400000000017bd6f7b400112f00000000007fdffff800116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r39_18 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,39),(2,29)] 0 18 26
      0x33333111530000005fbf5eddfbf400212f330000007fff7eddfff800215f40000007fbf7fd5fffc00014f50000007fff7fd9bffc00213f332300000000037fddffe800314f00000025ef5ad0f7ac00112f3330000002040010204000030000001fbb7edcfbe000222f30000003fff5fdefff800215f345300000007bf7fdedfec00313f4300000000777fdefdfc00114f220000003dab5aded5ac00112f3333420000001def7bde77bc00112f334440000000003000020000030000000ffc7fdb9ffc00124f434400000005ef6bdab7b400112f100000000007fdf9ff800214f00000007ff7fdfdff800116f34444400000001ef7bdee7bc00112f34334300000000ff7fdf77f800314f400000000ef7bde77bc00112f4434333000000007f7fdff9f800314f3000000000f7fdffbb800314f00000000eb7bd6f1bc00112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r39_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,39),(2,29)] 0 26 31
      0x335000007ffdf7f9ffe0000210f333444000007bdcf7b9ee7bc00112f333333333343000003ef7f7fcbfc0000211f35000003ffdf7fcffe0000210f4435000003fffd7fcffef000210f34000003efff3fcffffc00310f4230000037fff6fcffdfc00014f343000003ffbf7bcfffec00313f43000003ffbf7dcfffec00313f4000003efff7ecffffc00310f3434000000efff7fcbfffc00310f330000003f7f7fcefffc00114f20000001fff7fcf7ff800215f330000000eff7fcfbff800314f42243000000007f7fcffdf800314f3000000003f7fcffeec00313f2224300000000017fcffff000314f2203333000001ffff3fd7effc00214f4444300000000077fd7ffd800113f000001bdef3bd6f79c00112f3335000000feff7fdbb80000213f5000000fffb7fdbbfe000213f5000000fffe7fdbbff800213f43000000bfff77dbfefc00014f000000003000020000003000000ffcf7fd1fffc00124f423333000000000e7ddbf7ac00112f20000004efa77d3be9c00111f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r39_31 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,39),(2,29)] 0 31 41
      0x233333350000077fff3f9fdffc00113f4440000073def3b9ef7bc00112f100000000005fdfbff800214f000007ffff5fdffff800116f232234334000007b9ef6bdcf7bc00112f333332000007ffff75dffefc00210f350000002fff77defbfc00113f43000003bdef71def7bc00112f000005ffff7bd0000000110f33333000007ff7f7bdfdc0000111f332000007dfff7adfff7c00114f32000007fbff7b5fffec00014f2000001ffff7bd7fff400110f320000000fff7bdfbf7c00114f45000000000f7bdfffac00313f000004ad6f7a56b7bc00112f100000000007ddfbff800214f000007ffff7ddffff800116f3333333323000000000f7edfff9c00114f000005bdeb7adef5bc00112f3332000007fbf77f5fffc000114f5000007fffe7f5ffef800210f45000007feff775fffbc00113f344444300000000007f5fffe800114f000007bde6735ef33800112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r39_41 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,39),(2,29)] 0 41 59
      0x23000005efff7fd0000000111f2233000007afff7fda000000111f33000007cfff7fdb000000111f3000007efff7fdb800000111f33000006f7ff7fdf800000114f333000003faff7fdfe00000214f32000007fbfb7fdf600000014f3000003fbfd7fdfe00000214f24000007ebfe7fdbe00000211f3000003fbff7bdfe00000214f33000007b8e87bde600000112f22440000076f7f7fd8000000211f3325000006ff6f7fdfbc0000213f42000007ef7f77dbfc0000211f344000007ef7f7f9bfc0000211f330000073d6f739ef40000112f233000007efdf7fdbff0000111f33000007efef7fdbff8000111f250000000ef77fdfbfc000314f000006fff77fdfbfc000114f2334000007effd7fdbffd000111f = true := by decide +kernel

private theorem seed39 : checkOwnerSeed 30 39 = true := by
  have h : Free.Cover 30 ([(3,39),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r39_0) (Cheap.HC.of r39_18)) (Cheap.HC.app (Cheap.HC.of r39_26) (Cheap.HC.app (Cheap.HC.of r39_31) (Cheap.HC.of r39_41)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r40_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,40),(2,29)] 0 0 22
      0x3433444334000000039ef399cf7800112f44335000000001effdf6f7800213f00000003def79def7800112f344343400000001def39de77800112f3445500000000febfd7fbb800211f3443344150000000006ffd7fb9800211f00000000ce33de639800212f3000000007effdf7df800114f0000000020084a9080002000000001ef7956e7800122f43445000000001effddff6800313f34000000001ee39def7000112f000000000002040810002000000000efddbf7a800123f0000000000005000180000000000006bf8fffc000323f33220000000002ffcffed800311f41340000000006b785ef5800112f40000000002ffdfdfe800115f10000000000efdf7ff000213f4000000000008c210800020000000000e71cef7000122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r40_22 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,40),(2,29)] 0 22 32
      0x34111000005d7befb5f000000213f333000007fff6ff5fdfc000214f45000007fefedf5fffb800113f3355000003ffbeff4fffe800313f34500000000feff5f7bf800213f340000075bd6d70deb6800112f2000007fffeff9fdff800115f33333343433430000034bdaf785ed7800112f2000001fffeffd7fff000116f2000000fffeffdbfff000116f33343444340000007bce779de73800112f30000003ffeffde7ff800114f30000001fbeffdf7e0000213f33344340000001b9ef79d4f7800112f34343440000000bdef79daf7800112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r40_32 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,40),(2,29)] 0 32 41
      0x332115000007fffe3fdfff7800010f150000007ffe7fddfef800110f300000007fe7fdfdff800214f4555500000000027bdef7a800312f00000577ba3bdd5de800114f333333440000077bdeb79def7800112f333332000003fff6dfdfffc000315f32000007fffedddfdff800214f3330000000efedfdfbff800314f3440000037b56d59dab7800112f00000000008401084000200000000006bdef7b000322f000007fffeefdffff000116f10000000000f7df7ff000214f000007fffef7dffff000116f333334340000077bdef39def7800112f3333333440000073bdef59def7800112f33325000007f7febedfffd800114f45000007fdfededfff7800113f33334440000077bde969def4800112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r40_41 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,40),(2,29)] 0 41 59
      0x22333330000067bdef798000000112f22223344000005f6feffdf400000213f33000003f7fe7fdfc00000014f333400000772de779d400000112f3344000007dbeeffd7e00000211f2000007fbfe7fdfc00000214f3330000077bce779de00000112f2224000007ffbeffdffc0000110f222223335000007fff6fddffdc000210f330000001ff6ffdf7fc000213f340000037ad6f59d6f4000112f4000007fffaffdffde000110f23335000007fffcbfdffdf000210f33343440000077adcb79d6f5000112f = true := by decide +kernel

private theorem seed40 : checkOwnerSeed 30 40 = true := by
  have h : Free.Cover 30 ([(3,40),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r40_0) (Cheap.HC.of r40_22)) (Cheap.HC.app (Cheap.HC.of r40_32) (Cheap.HC.of r40_41))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r41_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,41),(2,29)] 0 0 23
      0x33440000000ffdffcfbff000214f43400000007bdef4b9ef000112f10000000001ffdedfe000214f00000007fdffdfdfe000116f344200000001fdff9feff000014f4500000003fdffdbebf000210f3400000003bdef13cef000112f400000000f9ffdff00000311f2500000001adffdff78000314f21200000001fdfddff6f000014f2200000001f9ff9ff6f000311f25200000001bdffddf7e000314f251500000001f5efdfb77000013f5000000001dfedff77000111f200000000a9f995373000215f5515500000000017bdef3a000312f00000000fdffdffbe000116f000000000004081020002000000007dfbd7edd000123f000000000004081020002000000003dfbd7eed000123f4000000001dffdffb7000110f50000000009ffdeffa000213f5000000000ddfdfffa000313f3000000000dffdfdfa000313f1000000000defdffdb000014f5000000000dffdefeb000213f0000000001ffdfffa000313f0000000001108410800020000000008cf5bcc2000122f330000000005ffdfbfd000014f0000000000080421000020000000005e75b9ed000122f45150000000001df9f7ee000012f0000000000108421000020000000001eb5b5ee000122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r41_23 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,41),(2,29)] 0 23 30
      0x333335000003fff5ffcffbc000210f5000003fffd7fcffbf000210f433242200000297b56f4bdab000112f3335000001fff9ffd7fbe000210f5000001fffcffd7fbf000210f4433442000000f7b8ef53dc7000112f33333344000000effdffd3fff000310f4300000067bdef13def000112f30000000001bfddffe000111f0000007ffdffddffe000116f0000001ffdffde000000213f333340000003ffdff5efff000213f0000003ffdffcefff000213f330000001ffdffde3ff000214f4400000016bdeb4a5ef000112f333330000001ffdbfdf77f000014f343344430000000001ffdf7fd000114f00000016adab5b56d000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r41_30 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,41),(2,29)] 0 30 34
      0x33333434000006f7bded5bdef000112f3340000077f7dfedffc0000110f3245000007bff9fecfff6000211f45000007fdfcfedfff7000113f3000007fffdeedfbff000214f45000007fdfdf6dfff7000113f342444000000001dfedfff7000113f000006f738e65b9c7000112f333323000007fefd7f5fffb000114f42000007fefdfd5fffb000114f4000001bffdff57fff000110f424400000201a440148800000000001ea193d4327a000125f000003fffdff80000000214f2000001fffdff90000000214f4000006fff5ff98000000111f44000006bff5ff9e000000111f000007dffdff9f000000110f1000007f77dff9fc00000114f44000006fbf5ff9fe00000111f22000007ff3dff9ffe0000114f000000420084010800001000007bded7b9ef78000022f0000008421080210800000000077bd4f79def4000122f23000007ff7d7f9fffd000114f000000102000810200001000007efddbf1efdf000023f25000007ff7ddf9fffd000114f2000007dffdf79ffff000110f12000007dffdfe9ffff000110f000001084010042100001000006f7bdef1bdef000022f42000001ff7dff97ffd000114f0000000421080010800030000007bdcf79def7000122f2244222200000091a51214e24000015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r41_34 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,41),(2,29)] 0 34 39
      0x3333450000077f7dbfdfdc0000113f3330000077ffdafdffdf000014f45000007bffdb7dffef000014f32000007fffdbf9fbff000214f43434000006673da7139ef000112f333000007fefddfdfb80000214f30000050a040850a100003000002f5e9d78f5e8000122f33000005fffd9fdff7f000014f332000007dffddbdfff7000014f3450000001ffddfde7ff000213f443000000003ddfdffee000313f4000006f6ad8b5b56d000112f35000003fffdefcefff000213f30000042821410a085000000000397dcaec5f72000121f33333335000007fffdf3dffbf000210f45000007effdf5dffbf000113f334450000000ffdf7df7bf000113f44000002f4bde15a5ef000112f4000001fffdfbd0000000213f333000007dbfdfbdfe00000114f3333000007f7fdfadfffd000014f32224000004f3bdea59def000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r41_39 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,41),(2,29)] 0 39 52
      0x2223000007fefdffdfb80000115f35000007fe7dffdfb80000214f2000007ff7dfbdff80000210f5000001ff7dffd7f80000210f40000077e7dfbd7ec0000113f23333332000007ffbdfedffa0000210f33000007fdbdff9ffe0000014f3000001febdffd7fe0000114f30000007fbdffddfe0000313f400000463bdee11de0000112f33333335000007ffddfbdffb0000210f2000007ffddfddfbf0000214f33450000001fddffdf7b0000210f44000002f49de95a5e0000112f233340000077eedfbd7ef8000113f235000007ffb5ffdbfe0000113f320000077ff5efdffdc000014f3344000006f7b5ef5bdec000112f4000007fff9ffdfbfe000115f22440000073ffcffcc000000211f222332000007fffcfedfdff000114f33000003fffcff9ffff000315f5000001fffcffd7dff000114f320000007ffcffddfdf000110f4400000463bcee11def000112f3323235000007fffd6fdffef000110f5000007fffd7ddffef000110f3344444000002f5b56d5adab000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r41_52 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,41),(2,29)] 0 52 59
      0x222253000003bf7df7c0000000114f334000007bdfdff9e000000014f331411114000007af5cbd5a000000112f33000002b5bded5a000000112f24000001effdffd0000000213f3344000003ebfdffde800000213f32000007efedffdd800000014f44000003effdbfde800000213f344000003effdfede800000213f334000004e3adae59800000112f = true := by decide +kernel

private theorem seed41 : checkOwnerSeed 30 41 = true := by
  have h : Free.Cover 30 ([(3,41),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r41_0) (Cheap.HC.app (Cheap.HC.of r41_23) (Cheap.HC.of r41_30))) (Cheap.HC.app (Cheap.HC.of r41_34) (Cheap.HC.app (Cheap.HC.of r41_39) (Cheap.HC.of r41_52)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r42_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,42),(2,29)] 0 0 26
      0x00000000008401084000100000000037bdcf78000322f0000007ffbffddffc000116f3350000003ffaffdeffc000215f20000003efbdfdeffe000314f433440000002f7aded6bd6000112f5555500000000037bde778000312f0000001ffbffdf7fc000116f0000000200081020400020000000dfbf7cf9fa000123f4500000006f3ffdfdfc000314f500000007f9ffdfdee000311f433500000007bbffcfdfe000313f4443000000003bffdfdee000311f400000007719ec798c000112f00000001fbffdfe00000311f4500000003abffdfef8000314f2200000003bbf7dfefe000314f1111200000003fbffdf6ee000311f24200000000ebe31d6c6000215f344200000001fbff5ff6e000311f3433000000017bde53b5e000112f000000008021084200002000000007bded7b9e000122f000000000021084000002000000007bded7bde000122f000000000008102040002000000003bf7cfdea000123f44000000000021084200002000000001b5ed7bd2000122f1000000000021084200002000000000bde97bda000122f0000000003ffdfffc000116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r42_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,42),(2,29)] 0 26 32
      0x44000001ffebff40000000111f333000007bffbff5c000000214f44000005efebff5f800000111f2000007b7fbff5fc00000110f23000007fe7bff5ffc0000114f43000005ffebff5ffb8000111f2000007bff3ff5fffc000110f2000007bff9ff5fffe000110f423000005ffeb7f5ffbe000111f12000007bffbef5fffe000110f000001020000106040001000006fdfbf74f9fa000023f000001084210042100000000006f7b9ed5bdee000122f1000007bffbfe5fffe000110f420000037ffbff4ffee000311f2224424420000012361244ca48000015f333000007fbfbff9f600000214f33000007ffebff9f7f8000214f3450000077ffbfb9ffee000211f3330000007efbff9dffe000314f344000000003bff9ffde000313f000005eb6bda95b5e000112f3340000037efbffcff80000211f34330000001ffbffcf7fe000214f34000001ee7bdec73de000112f33000001ff7bffd77c0000214f2000001fefbdfd7ffe000314f4330000000fbbffd7bfe000313f4000001ef7bdcd7bde000112f33122000000ffbbfddbefe000011f32000000003bffdbfee000311f000000f3fbf9d9fce000114f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r42_32 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,42),(2,29)] 0 32 40
      0x555500000000037bdef78000312f000007fffb7fdfffc000116f3333450000077febbfdffe8000211f3000007fffabfdfdfe000014f335000001fffbbfd5ffe000213f3444000005af6a9ed7b56000112f333213000006bf7bd7dff80000114f33000005fffb9fdff7e000014f34444000005ef7b9ed7bdc000112f3333335000007fffbef9fffc000110f3440000056f7bce97bde000112f3333000007fefbf7df780000214f321335000006fdf3f7cfdf8000212f345000007effbe7dffbe000113f3000007fffbf5df7fe000214f3330000001efbf7df7fe000314f30000000ffbf7dfbee000114f500000000bbf7dffbe000313f4000001ee73c4d739e000112f33333222000005ef7bdad7bde000112f0000000000210842000030000000003dcd7bdc000222f000007fffbfddfffc000116f333334350000007dfbfeddff6000113f42000005eb7bded5bde000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r42_40 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,42),(2,29)] 0 40 59
      0x22220000073ffbffdc000000211f1130000073fbbbfdc000000114f331000007dbfbff5f000000014f33340000035ffbffcf000000211f34000005cb7bdec5000000112f2300000777fbffdfc00000111f230000077dfbffdff00000111f3000007fefbffddf80000114f4000007ff7bffdff40000110f2331140000077fbbfedffe0000211f300000007bbffdfde0000211f40000076dbbb6ddda0000114f340000077fdbffdffe0000111f3000007ffebffddff8000114f340000077ff3ffdffec000111f00000000008401084000200000000017bdef78000322f000007fff9ffdfffc000116f3233334441000000007affdf7de000113f000005ef5aded7ade000112f = true := by decide +kernel

private theorem seed42 : checkOwnerSeed 30 42 = true := by
  have h : Free.Cover 30 ([(3,42),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r42_0) (Cheap.HC.of r42_26)) (Cheap.HC.app (Cheap.HC.of r42_32) (Cheap.HC.of r42_40))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r43_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,43),(2,29)] 0 0 24
      0x33450000001fb7ff5f7fc000313f340000001ef7bd4f7bc000112f34420000000fb7fbdfbfc000313f20000000ef7fddfbfc000314f43440000000ef739cf3b8000112f400000006b7ffdfd80000314f50000000737ffdfdc0000314f00000000021084000000300000007b5ef5bde0000122f500000007b3ffdfdfc000314f500000007f5ffdedfc000014f11200000007b7ffcfdfc000314f1515200000003f7efde9f4000313f500000007b7ffdf5fc000314f2500000007f3ffdf9ec000311f50000000037fbdfdec000111f20000000631f5c61e8000215f443500000003b7ffcfefc000313f4300000002f7bdcf6bc000112f4200000000f6ffdff7c000314f341200000000f7ff9ff7c000314f344400000000f6bd0f734000112f3300000000001214000000200000000f7adcb7bc000122f33550000000073ffdff8c000311f00000000000a0280000020000000077b5cd79c000122f0000000000421284000020000000037bdcd7ac000122f550000000013bfdffe4000311f444200000000177fdb7f4000010f0000000017ffdb7f4000310f40000000017b9cf7b4000112f0000000007ffdfff8000116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r43_24 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,43),(2,29)] 0 24 32
      0x333325000007fef7ef5fff8000113f3332000003def7ad4f7bc000112f333333311114000007fbf7ff1fffc000014f2000001fff7ff97ff8000215f330000007ff7ff9dfdc000111f22220000047e223f111f8000114f3333000003ffe7ffceff8000214f2000003eff3ffcfffc000310f3000003fff77fcfefc000014f334300000000f7ffcff7c000314f3240000039ee33dcf718000112f3343334000001def7bdc77bc000112f333000000ff77ffdbfc0000213f3332000000fff7ffd3efc000210f30000000ff7ffdbbfc000113f4000000ce77bdc33bc000112f00000000008401080000100000000077bdcf78000322f0000007ff7ffddff8000116f30000003ff7ffdeff8000116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r43_32 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,43),(2,29)] 0 32 38
      0x555500000000075bdef78000312f000007fff7dfdfff8000116f333223000001000000400200001000006fff7ed9ffdc000221f43234000003dee72dcf738000112f34000003fff5f7dfffc000110f240000010c0060430200000000006b3f5978cfd4000121f333345000007f7f7f3dffdc000113f3324000003def7b1cf7bc000112f333000007fdf7fddef00000214f33430000003ef7fddeffc000314f34000003dcf7bdce7bc000112f3333333000007f7f7fedec00000214f3000007fdf7fedff00000113f333000007ffb7fedefe0000214f3000007ffe7fedeff8000214f43000003fff77edfefc000014f3000007f7f7bedfffc000114f000002040000004080001000005fbf7eedfbf4000022f35000007fdf7f6dfff4000113f3000007f7f7fcdfffc000114f5000007fff7fe5fff8000215f3000003f7f7fecfffc000114f40000017ff7fed7ffc000110f3000000fef7fedbffc000314f30000007ef7feddffc000314f432422200000080272440138000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r43_38 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,43),(2,29)] 0 38 52
      0x34400000677f7ff9c000000211f331334000006f7f7ff9fc00000211f3300000356f6bd8f400000112f233000006fdf7ff9ff00000111f33000006fef7ff9ff80000111f3000007ff77ffdbfc0000114f23000007ffd7ffdbff0000114f22323333000007fff3ff9effc000214f30000001ff3ffdf7fc000114f30000035ef3bd8f7bc000112f00000000008401080000200000000057bdef78000322f000007fff5ffdfff8000116f3234000007ffd6ffdfef0000210f3333300000002f6ffdfefc000314f4000003ded6bdcf6bc000112f33333335000000fff77fdbbfc000113f45500000000f37fdffac000311f000003d6f73dcb7bc000112f223335000007ffb7bfdf7e0000010f115000007fff7bddfff4000110f42000007f7f7beddffc000111f11500000007f7bfdfdf4000110f150000000033bfdffec000311f400000041002080104000000000518b68c5b460000124f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r43_52 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,43),(2,29)] 0 52 59
      0x22230000077ff7ffd8000000114f1000003bef7ffc0000000314f34000007bbf7ffda000000213f34000007bff77fda000000213f33340000003ff7ff9c000000211f0000039af73dcc000000112f22 = true := by decide +kernel

private theorem seed43 : checkOwnerSeed 30 43 = true := by
  have h : Free.Cover 30 ([(3,43),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r43_0) (Cheap.HC.of r43_24)) (Cheap.HC.app (Cheap.HC.of r43_32) (Cheap.HC.app (Cheap.HC.of r43_38) (Cheap.HC.of r43_52)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r44_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,44),(2,29)] 0 0 26
      0x000000000fffddff0000215f0000007fefffddff0000116f555000000000f7bdef70000212f0000003fefffdeff0000116f400000017efffd7400000213f33411500000017eddf9f7e8000212f350000001fefdfd77f8000213f350000001fafffdb7f8000313f3300000006efffdf5f8000314f3400000015ad5bda568000112f40000000fafffdfbe0000314f550000000fe9ffdfbe8000311f50000000fefbfdfbf0000010f11150000000fafffd7bf8000314f2500000001ef7fdfb78000114f500000000afffdfbb8000314f5000000006f7fdfbd8000114f20000000ead8bd5b10000215f3434200000006effedfdf8000314f43400000005eb7aded58000112f3433400000001ef7bdee78000112f43300000001ef7bdef78000112f344300000000ef7bdef38000112f44444000000006f7bde758000112f0000000020a64be000002000000000f59941e8000120f000000000fffdfff0000116f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r44_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,44),(2,29)] 0 26 33
      0x313000007fdeffedfd00000210f3000007ffe7fedeff8000014f1132222000000202010100800000000006cdc766c3b30000124f34000005dfefff5f000000211f34000005feefff5ff80000211f5000007ffef7f57ff8000213f34330000001fefff5f7b8000111f40000079cef7b4e778000112f31000007bdebff9e000000114f332000007ffefef9dff8000214f334000007bdef6b9ef78000112f1000001084010842100003000002f7adef4bde8000022f12500000037efffceff8000110f000003ff6dff86ff8000114f000000000421004200003000000000bded7bd0000122f000001ffefffd7ff0000116f333332000000ffefff9bff0000215f330000003def7b9af78000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r44_33 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,44),(2,29)] 0 33 39
      0x3335000007ffefb7dfff0000215f334000007bdef33def78000112f3334000007b7efdfdfc00000113f3322000007fbefcfdeff8000111f33000007fbefdf5fff8000014f33000000ffefdfd7fb8000114f33000000fbefdfdaff8000111f33000006a5ef4b52f78000112f3333000003ffef6fdfef8000014f344000007bdef6bdef78000112f1000000000ff7d7ff0000214f000007ffeff7dfff0000116f323000007dfe7fbdfff0000114f231000007ffc7fbc3ff8000114f4000003ffaffdc0000000111f4000005ffaffdd0000000111f4000006ffaffdd8000000111f000000020084000000001000007bdef79de000000222f4000007dfaffddf000000111f243000007fdaffddfe00000111f2000006ffcffddfff0000110f000002040010005180001000005fbe7eddfae0000023f000001084010842100001000006f7aded5bde8000022f15000007ffefbddfff0000010f11122000007ffaffd9fef8000111f224350000000febfddfbe8000311f22500000000effddffa8000114f25000000000ffddfef0000111f0000008dc51198a20000015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r44_39 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,44),(2,29)] 0 39 59
      0x223342000004ffe7ff58000000211f33000006bde77bd8000000112f310000077befff5c000000014f3440000057fafff5c000000211f3300000739af7bdc000000112f233000005dfefff5f000000111f233000005f7efff5fc00000111f3000007fbefffd7e00000114f4000007fdefffdfd00000110f333342000005feefbf5ff80000211f32000007feeffdddf80000214f33000003bcef39def00000112f3000007ff6fffd7fc0000114f3000007ffafffd7fe0000114f3000007ffcfffd7ff0000114f10000000007ffd7ff0000214f000007ffe7ffdfff0000116f333000007ffeaffdf7f8000114f32000007ffebfbddff8000214f344000007bdea7bdef70000112f1000000000dffd7ff0000214f000007ffedffdfff0000116f333333342000005ffeefddf7f8000113f3000007ffeeff9dff8000214f45000001ffeeffcf7f8000113f330000031dee798ef78000112f335000007ffed7fdffe8000110f334000000002f7fdffe8000110f000007bded7bdef68000112f = true := by decide +kernel

private theorem seed44 : checkOwnerSeed 30 44 = true := by
  have h : Free.Cover 30 ([(3,44),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r44_0) (Cheap.HC.of r44_26)) (Cheap.HC.app (Cheap.HC.of r44_33) (Cheap.HC.of r44_39))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r45_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 0 22
      0x5000000059fffdfd00000314f000000004210840000002000000069def5bd80000122f250000000797ffdfdf0000314f500000007dbffdfde0000011f12000000079f7fdfdf0000314f1115000000079fffdedf0000314f00000002108401080000000000005cf7bde570000322f200000004527f8a4f0000215f2000000039fffdfee0000314f50000000397ffdfef0000314f00000002108401080000000000001cd7bdee70000322f112200000003dbfddfee0000311f215000000039fffdeef0000314f00000003dfffdfaf0000010f51200000003d7efdf8f0000313f40000000294f5568e0000215f4200000000dff7dff70000314f300000000012054100000200000001de5789e70000122f100000000d7ffdefb0000014f100000000deffdbfb0000214f1330000000080088050000020000000056f31dab0000122f15000000005fbfddfd0000010f100000000414c94c000002000000001eb3083d0000120f4122000000000fff5ffa0000011f40000000010800c0800001000000000f7a52f60000222f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r45_22 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 22 25
      0x310000003ddffedef00000211f0000003edfffdef80000314f30000003fdbffde7f0000014f50000003fddffceff0000213f3450000003f9fdfdeff0000313f20000003edff7deff0000314f350000001fddffde7f0000113f4400000028000054100000200000010d857886c0000122f50000000f9fffdf000000313f40000000001084200000030000001bdef79d600000021f10000001ddbffdf700000310f44441410000001fddffcf7f0000010f111220000001fdbdfdf7e0000310f130000001fdff7df7e0000014f111114150000001f9fffdb7f0000313f44150000000fdbffdf3e0000310f4300000002dfffdf6f0000314f4441001500000007ddfbdf800000114f0000000082001000000030000000f5d7fcfbf0000124f2110000000bd7cfdfbf0000312f150000000fdffedfbe0000215f50000000f9fff5fbf0000313f330000000edfffcfbf0000314f550000000fddfbdbbf0000114f5000000039fffdfaf0000313f00000004891a02040000200000003564009ab0000122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r45_25 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 25 28
      0x33333333000001ff9fffd3fe0000214f4443000001ffdf7fd7ef0000014f2000001ffdfbfd3ff0000214f5000001ffdfdfd7fe0000215f2000001fedff7d7ff0000314f42000001ffdfff57fe0000215f32000001ff5fffc7ff0000014f3000000ff9fffd3ff0000114f450000000fcfffd7bf0000113f4300000002dfffd7ef0000314f2400000043061301830000112f31000000f7dfffcbc00000213f1000000fbdfffcbe00000213f35000000ff5fffcbfc0000213f3000000ffddffdbff0000214f3000000ffdfbfdbf70000014f2000000ffdfdfcbff0000213f000000ffdff7dbff0000214f2000000ffdffbcbff0000213f000000ffdffddbff0000214f000000421084010800001000000bdcf7adaf70000321f000000ffdfffcbff0000214f0000007fdfffd9ff0000114f0000003fdfffdaff0000114f2400000003dfffdbef0000114f2000000b21d90c8870000111f3333420000007ed7ffddff0000314f50000007fdbffddfe0000311f20000006fddffddff0000310f34420000005fdffbddff0000014f450000007fdffeddfe0000215f20000007bdfff5dff0000014f330000003fcfffdcff0000114f444000000039fffddef0000313f4440000003850e01c280000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r45_28 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 28 32
      0x44000002ffdffe58000000210f440000037fdffe5c000000210f44000003efdffe5f800000210f000007fbdfff5fe00000014f3000007ffcfff5dff0000014f11000001084010042100002000006f79def5bde0000021f42000007efdf7f5bff0000010f23000006ffdfdf5ffb0000014f14000003ffdffd5fff0000315f3000007f7dffe5fff0000014f12000001ffdffe57f70000210f30000000edfff5fbf0000314f5000000079fff5fdf0000313f44140000066bc14c57820000110f33333335000007ff9fff9fbe0000210f5000007ffcfff9ffe0000215f3000007fdd7ff9fff0000114f5000007ffdbff9ffe0000215f2000007ff5dff9fff0000113f3000007ffdeff9fdf0000014f430000077fdfef9ffd0000014f2000007ffdffd9fbf0000210f35000007ffdfff1ffe0000215f2000003ffdfff8fbf0000210f3000001ffdfff93ff0000214f30000001ddfff9f7f0000114f422220000001100880440000000000000c806403200000121f43335000003ff9bffcfff0000313f2000003feddffcfff0000314f42000003ffdff7cbff0000214f40000007fdfffcdff0000213f0000003fdfffceff0000113f50000001fdfffcf7e0000215f24400000378d8f78c6c0000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r45_32 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 32 36
      0x34000007efdff7cf800000213f33000007ff9ff7cffe0000213f45000007efcff7dffb0000113f323000005ffdfb7dff70000014f2000007fddff79fff0000014f35000001bfdff7d7fe0000114f2500000007dff7dfdb0000113f440000076b8eb795c70000112f1000005ff5ffbd0000000111f4000007bf5ffbde000000111f23000007f6dffbdff80000114f3000007f75ffbdffc0000114f2000005ffcffbdfff0000110f2000005ffdbfbdfff0000110f23000007ff5dfbdfdf0000111f1132000003f7dffbcffd0000114f224420000059e49b3cd360000015f4000007bf9ffdde000000111f000000000040810000001000007efdfbd5e800000223f4000007f79ffddfc00000111f000000408100040000002000007bb5efddbe00000123f4000006fddffddff00000110f2000007fadffddff80000114f2000007fb5ffddffc0000114f3000007ff9ffddfee0000111f000004210840108400000000003ded3bdcf7b0000122f4000006ffddfddfff0000110f1122000007ff9ffcdfef0000111f000004210840108400000000003ded7bd4f7b0000122f132000003ff9ffdcfef0000111f4000000ffdffdd7ff0000110f223500000007dbfddfde0000311f2000007a018f4071e0000015f3335000007ff9ffecffe0000213f2000007f7cffedfff0000114f32000007ffdfbecfff0000213f3343300000007dffecfdf0000213f420000076b8eb695c70000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r45_36 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 36 40
      0x3333243000007eedf7fdbf80000111f5000007ffd77fdffe0000110f5000007ffdd7fdffe0000110f22000006ffdf3fdfbf0000114f115000007ffdf7ddffe0000110f50000003fdf7fdebf0000114f50000000fdf7fdfbe0000110f2440000014ed529dea50000015f233000007f5dfbfddf00000111f250000077edfbfdfd80000114f23000007f7cfbfddff0000111f250000077fddbfdfdf0000114f32000007f7dfbf9dff0000111f400000077dfbfddff0000111f42000005fccdbf9db70000015f244000003dfdfdedf000000211f3000007b7dfdfdfc00000114f3000007fbdfdfdee00000111f25000007bf9fdfdfee0000114f000000420084010800001000007bdcf5bdef70000022f132000007fbdfdedeff0000111f32000007fbdfdf5eff0000111f32000001bfdfdfd7ef0000114f33000000fbdfdfdaff0000111f0000004210840108000010000003dcf5bdcf70000322f2000006d38fda51fb0000015f3233000007bfdfefce000000213f3332234500000003dfefdfe70000113f0000013bdee49def0000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r45_40 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 40 43
      0x2325000007fedbffcff80000213f350000077fd9ffdffe0000111f32000007ffdbf7ddff0000113f34450000001f9bffdf7f0000313f500000003dbffddef0000113f4400000778d8f79c6c0000112f2000000100040800000001000006efddbf58000000223f000000100040810000001000007cfddbf5e000000223f44000003efddffde800000114f2244000007bf5dffcffc0000111f2000000420084010800001000007bdcd7bdef70000022f1132000007fbdddfdeff0000011f5000001084010842000000000006f79deb5bde0000122f22000007bfddfdcfff0000111f2000007ffddff5ffb0000110f3000003bfddffcfff0000111f5000001ffddffd6ff0000114f000000084010842100003000000779def59de0000122f45500000007d9ffdfde0000311f100000003ddffcfef0000111f4000002ca0c59458b0000015f3333335000007ffceffdffd0000110f5000007ffdaffdfdf0000114f5000007ffdcffdfdf0000114f3000007ffde7fdbff0000214f32000007ffdeff5ffd0000110f5000003ffdeffcfdf0000114f2000000ffdeffdbff0000214f35000000009effdffb0000313f400000008804402200000100000107483a41d20000021f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r45_43 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 43 48
      0x340000077f5fffc8000000114f4000007df5fffdb000000214f3000007f75fffcfc00000114f332000007ff5f7fdbfc0000214f2000007ff5fdfdbfc0000214f4000003ff5ff7dffc0000315f32000003ff5fffcbfc0000214f000000ff5fffdbfc0000214f33000007535e5789ec0000112f3000007df9fffdf000000113f000000000040810000001000007ef9fbf5e800000222f000007f79fffdfc00000113f33000007fe8fffdffe0000314f332000003ff9f7fdfee0000014f35000005ff9fbfdff60000014f5000007ff9fdfcffe0000213f3344000001ef9fffd7fe0000310f43000000079fffdfde0000313f44000007438e1781c60000112f3235000007ff8fffcffe0000213f32000007ffcfbfd7ff0000113f333000001ffcfffd5ff0000114f4500000007cfffcfdf0000213f5000000038fffdfef0000313f500000001cfffd7f70000113f0000076b8eb795c70000112f223223000007fdd7ffdbf00000114f20000008401084210000010000077b96f79dee0000222f250000077fd3ffdffe0000011f5000007ffd5ffdfef0000110f5000007ffd77fdffe0000010f2000007ffd7bfdbff0000114f12000007ffd7fddfef0000110f5000007ffd7ff5fef0000110f2000007ffd7ff9bff0000114f315000001fbd7efd7bf0000113f2120000001fd7ff9f7d0000111f41200000003d7ff9fed0000111f44000001a8913516260000015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r45_48 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 48 56
      0x330000037fdffedc000000111f4000007afdffdde000000014f14000007bbdfff5e000000014f000007afdfbf5e000000113f0000008401084200000030000005bdef799000000222f000007dfdfffdb000000115f2400000777dfffcc000000213f3000007e7dfffdb800000214f32000007f79fffdbc00000214f2000007f7cfffdbc00000214f32000005f7dfbfdfc00000014f5000007f7dff7cfc00000213f34000001f7dffed7c00000211f3000007638eb795c00000112f214330000076bdef79d800000112f12100000082000843000000000000779dcf71ce00000222f10000003bdbffdee00000311f000007ebdfbf5ee00000113f3333332000007fddfefdfb00000210f32000007fddffddfb00000210f3000007f5dffedff00000014f33100000001dffedfe00000211f00000139dee49de00000112f34000007eedfffcf800000213f3000007fcdfffdff00000114f5000007fe9fffcff80000213f5000007fecfffcff80000213f000000100040810000001000007eedbbf5ef80000222f2000007feddffdfb80000014f32000007fedfbfcff80000213f2000007fedff7dfb80000210f3430000001000408000000030000002edfbf5ef80000222f400000006dfffdfd80000314f400000000dfffdff00000314f0000076888b794400000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r45_56 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,45),(2,29)] 0 56 59
      0x3000003ffdffec0000000111f2444000002fddbf7c0000000113f1000004ffdfdfd0000000114f10000067fdbffd8000000011f1000006bfdfff58000000010f000000084210800000002000006d79def58000000122f112000006fbdfffd0000000010f111111122120000067eddfbd0000000013f1111000006fedfdfd8000000014f111414000006fd9fedd8000000011f144000004ffcfff58000000011f11000002ff5fffc8000000014f000000ffdfffd0000000015f40 = true := by decide +kernel

private theorem seed45 : checkOwnerSeed 30 45 = true := by
  have h : Free.Cover 30 ([(3,45),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r45_0) (Cheap.HC.of r45_22)) (Cheap.HC.app (Cheap.HC.of r45_25) (Cheap.HC.app (Cheap.HC.of r45_28) (Cheap.HC.of r45_32)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r45_36) (Cheap.HC.of r45_40)) (Cheap.HC.app (Cheap.HC.of r45_43) (Cheap.HC.app (Cheap.HC.of r45_48) (Cheap.HC.of r45_56))))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r46_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,46),(2,29)] 0 0 25
      0x3330000003ebfffdef80000213f20000003fbf7fd6fe0000214f20000003fbfbfde7e0000210f1200000037bffedefe0000014f30000003fbfff9efe0000213f20000003f3fffcefe0000014f0000003fbfffd6fe0000313f0000003fbfffdafe0000213f0000001fbfffde7e0000313f4000000048612024200002000000023924001c0000122f0000001fbfffdf7e0000114f0000000fbdffdfbe0000313f0000000fbeffdfbe0000313f300000008002084200000200000007bccf5b9e0000122f00000005bfffdfd00000213f4200000006bfbfdfde0000314f334400000005bdaf5ade0000112f34414300000003bdee5bce0000112f00000001bfdfdff60000213f200000000bfff9ff60000314f3300000000021880000000200000001bdc71bd60000122f400000000bfffd7fa0000115f14000000000212842000002000000003de95adc0000122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r46_25 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,46),(2,29)] 0 25 37
      0x2000007ffbfefd7fe0000115f1000005febff7d0000000111f000007bfbff7de000000214f3000007debff7df000000111f410000076fbbf7df800000311f2000007ebbff7dfe00000114f3000007febff7dfb80000111f1000001020400102000000000006fdb9f7cfde0000123f22000007febfb7dfbe0000111f22000007febff3dfbe0000111f2000007ffbff5dfee0000011f22000007febff75fbe0000111f233330000000dbbf7cf9e0000113f40000058aadb15db60000015f3000007ffbffbdffc0000116f3000007ffbffddffc0000116f33000000001ffedff40000111f000007ffbffedffc0000116f2000007ffbfff5ffc0000116f000007ffbfff9ffe0000114f3334432000002f7bdef4bde0000112f333000001ffafffd7fe0000213f3434432000000b7adaf53d60000112f34000000ffbfefdbfe0000313f34000000f7bdef5bde0000112f3320000007fbfbfddf60000014f334400000077bdaf59de0000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r46_37 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,46),(2,29)] 0 37 45
      0x2233344000006f7adef5bde0000112f23135000007fbb5ffdea00000114f3000007ffb3ffdf7e0000014f113000007efb7fddffe0000014f50000007fb7ffddee0000110f50000000fb7ffdfae0000110f100000001b7ffd7f60000214f000006dbb36dddb60000114f3000007ffbbffdffc0000116f000000001084010800002000000002d7bdef40000322f000007ffbdffdffc0000116f000000003effdffc0000214f000007ffbeffdffc0000116f333333343000006f6bd6f5b5e0000112f33120000004020201010000000000073f1f9f8fce0000124f4000003fbbfdfc0000000111f222235000007bf9fdfdfee0000114f20000008100040810000010000077ebddbd7ee0000023f2122235000000bfbfdfdbee0000114f220000000310840188000010000000caf53de360000322f242000002bc9857930a0000115f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r46_45 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,46),(2,29)] 0 45 59
      0x23000001ffbffdc0000000211f144000005dfbf7ed0000000213f1111000005ffbffbd0000000010f000000d7bd6bd0000000114f12000006ff9ffdd8000000211f4000006ffbffd98000000211f1000006ff1fff88000000114f2223000007efbfffdf000000110f22234000007fd9fffdf700000210f3000007fdbeffdff00000213f33334000006f59cef5bc00000112f4000007febfffdf780000110f3334000007ff3effdf7c0000210f3000007ff3ff7dffc0000213f334000006f73ce75bdc0000112f3000007ef9fffdf800000213f33000007ff9effdffe0000213f33000001ff9fffd7fe0000313f343000000029fffdfee0000314f000006e79cef53ce0000112f = true := by decide +kernel

private theorem seed46 : checkOwnerSeed 30 46 = true := by
  have h : Free.Cover 30 ([(3,46),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r46_0) (Cheap.HC.of r46_25)) (Cheap.HC.app (Cheap.HC.of r46_37) (Cheap.HC.of r46_45))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r47_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,47),(2,29)] 0 0 26
      0x10000007b7bffdde00000311f20000007f3fffdcfc0000210f50000007f1fffddfc0000313f0000007f6fffddfc0000014f30000007f77ffdcfc0000014f320000006f7dffddfc0000310f20000007f3fbfddfc0000313f50000007f7fdfddf80000215f20000007e7ffbddfc0000314f20000006f7ffdddfc0000014f320000007f7fff9df80000215f3000000067fffdddc0000314f5000000033fffddec0000313f3000000007fffddf40000314f5000000007bffddf80000311f00000011001808c0000020000006a018095000000122f3350000003d7fff9ef00000213f344350000003f7fffdcf80000215f3000000297bded4bc0000112f000000001084010800002000000006f7bde700000322f0000001f7fffdf780000116f330000000404000a00000020000000b7bded5bc0000122f1000000007fff9fd80000214f000000077fffdfd80000116f342000000027f7fdfec0000314f432000000027fffd7ec0000314f44000000017b5ed6ac0000112f1000000007fff9ff00000214f000000017fffdff00000116f000000007ffddff80000215f000000004421086000002000000003bdcd7980000122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r47_26 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,47),(2,29)] 0 26 38
      0x1000000007fdf9ff80000214f000007ff7fdfdff80000116f000002100421000000001000001ef7bcec0000000222f22333000005fa77efdfb80000113f1000000421004010800001000007bd6f6bdef40000022f32000003df7fefcff40000114f50000000f7fefdfb40000114f000000004200842000003000000033def5bcc0000122f0000037e7d6fcfac0000015f000000002100421000003000000005ef79de80000122f000007ff7ff7dff80000116f3000007ff7ffbdefc0000110f33000007ef7ffdcf800000214f3000007ff77fddefc0000014f333424000005ef73dcd7b80000112f333333000003f77ffecffc0000114f42000005cf7bdec7bc0000112f3333000007ff6fff5dfc0000014f34000007fe7fdf5ffc0000113f33000007fb7fff1ffc0000114f345000000017bff5ff40000311f0000056f6bde17b40000112f000007ff7fff9ffc0000114f33334432000003fb7fff4ffc0000014f30000001f7fffcf7c0000214f3000000ee7bde473c0000112f2000001ff7fffc7fc0000115f3332000000ef7ffddbfc0000014f444000000ef7bdcd3bc0000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r47_38 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,47),(2,29)] 0 38 46
      0x33215000007ed4fffdfd00000310f334000007bf5ff7dffc0000014f2000007ff5ffbcffc0000214f3350000003f1fffdefc0000313f30000000f5fffcfbc0000214f000005ed5bd2d6bc0000112f22332000007ff6ffbdff80000215f3441000000016fff9ff40000213f000005ef6bdad7b40000112f0000000004210840000030000000073ded7b80000222f000007ff77ffdff80000116f22333000007ef7bfddffc0000014f334000001ef7bdcd7bc0000112f333000007fd7dffcff00000214f3000007ff5dffdfbc0000114f332000003ff7d7fdfec0000014f333450000000f7dffdebc0000113f3000000027dffdfec0000314f000005ed595ed6ac0000112f2323000000120090048000000000007cd7e6bd35c0000121f320000022a51568ab400000000005c52e2951480000121f33000005ff7fbf9ff40000114f00000014140a0a0400000000007eb6bb595f80000124f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r47_46 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,47),(2,29)] 0 46 59
      0x311000003df7b7fc0000000114f3314000003ff7fdf80000000213f3000001cf7adec0000000112f23000006ff7fffc8000000115f24000003bf7dffce000000111f000007bf7fffce000000115f3000007df7fffde000000110f23000007f77fffdec00000110f3333333000005eb7bded7a00000112f232000007fd6fffcff00000214f333000007dd7ffbdff00000014f334000005ed6bdad7b00000112f3333344000005ee7bded7b80000112f233000007ff2fffdffc0000113f333334000005af2bded7b40000112f = true := by decide +kernel

private theorem seed47 : checkOwnerSeed 30 47 = true := by
  have h : Free.Cover 30 ([(3,47),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r47_0) (Cheap.HC.of r47_26)) (Cheap.HC.app (Cheap.HC.of r47_38) (Cheap.HC.of r47_46))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r48_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,48),(2,29)] 0 0 27
      0x5000000beffffd8000000210f33000000faffffdbe00000314f3000000fe7fffdbf80000214f000000febfffdbf80000214f000000fef7ffdbf80000214f3000000fefbffdb780000014f2000000fefdffdbb80000014f000000feff7fdbf80000314f2000000fefffb5bf80000213f000000fefffddbf80000314f30000007effffd9f80000314f10000003effffd8f80000210f400000006ffffdbd80000314f00000000204880900000200000090113148080000122f10000007effff5df80000114f30000003edfffdef80000214f11111200000036ddbb4ed80000114f0000000effffdf000000310f34340000001effffd7780000314f0000000ef7bdc7780000112f0000000002040810000020000000efdfbd7a80000123f3300000004005a02800000200000002f7a5cd580000122f00000002ffffdfe80000115f43200000000fbffd7f00000311f300000000084110000000200000000f73cc7700000122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r48_27 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,48),(2,29)] 0 27 40
      0x000007fedf7fdff80000214f4112000003eeff75dfe80000114f4000004280842148000000000003d6d735cb680000122f000007feffbfdff80000115f4000003faffdfc0000000111f3000005feffdf50000000214f224000007f8ffdfdef00000111f11122000007faff5fdef80000111f000000102000810000001000007eedf9f5ef80000023f22000007faffdf9ef80000111f33000003faffdfcef80000111f0000000008421000000010000001ef79dcf780000022f50000000effdfdfa80000114f44000000fc791f8f200000015f00000000ffefdff00000215f000007feffefdff00000116f300000000fff7dfb00000111f000007fefff7dff00000116f33000000007ffbdfd00000111f000007fefffbdff00000116f3300000000bffddfe00000111f000007fefffddff00000116f1000007fefffe5ff80000114f333000007fefbff5ff80000113f3333000003def3bd4f780000112f3000007feffff9ff00000116f34330000001effffcf780000214f000003def7bdcf780000112f33434330000019ef7bdc7780000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r48_40 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,48),(2,29)] 0 40 49
      0x335220000076a7f5fd8000000011f40000077a3fdddc000000011f50000076a7fddcc000000313f1220000077a7ddbd4000000112f000000060089000000002000003787f56dc000000125f33000007fe7effdff80000214f333000007fe7fff4ff80000114f11115000000400102040800000000005ba76ed9bb00000122f340000025e76bd0f780000112f3000007febfffdff00000116f20000077edfffdc000000214f332000007feddff5ff80000213f33000007fedfff9ff80000214f40000001edfffdf780000214f40000035ed5bd8f680000112f00000000efffdff00000215f000007feefffdff00000116f100000000f7ff5ff00000214f000007fef7ffdff00000116f3000007fefbffdff00000116f33332000007fefdfbdfb80000114f343000003def5b9cf780000112f3213000007fefefbdfd80000114f50000003efeffdef00000215f00000080204090200000000000376dcbb4ed80000124f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r48_49 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,48),(2,29)] 0 49 59
      0x3000003fcffffc0000000214f1333000003dce7bdc0000000112f2223000007beffffdc000000110f223333000007f6feffdfc00000214f334000007f6ffff9dc00000210f300000016ffffdf400000214f00000356f6bd8f400000112f3000007faffffdde00000110f33000007f8ffffdfe00000214f35000007fcfeffdfd00000014f33340000001cffffdf700000214f000003d8f6bdcd700000112f = true := by decide +kernel

private theorem seed48 : checkOwnerSeed 30 48 = true := by
  have h : Free.Cover 30 ([(3,48),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r48_0) (Cheap.HC.of r48_27)) (Cheap.HC.app (Cheap.HC.of r48_40) (Cheap.HC.of r48_49))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r49_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,49),(2,29)] 0 0 27
      0x3111000000edfbf7cb800000212f44434000000fdffff5bf00000210f000000000408102000000000000fdfbf7c3d00000222f44000000adab7b52d00000112f10000003dffefdc000000211f310000007d7fff9df00000214f50000007dafffddf00000313f43450000003dbfffdcf00000313f30000000cffffddb00000314f000000356f7bd8b00000112f3340000003def7bdef00000112f100000015fffedf400000213f0000001dfbffdf700000014f50000001dfdffdf300000014f0000000000800060000020000001dff3fdf100000023f110000001cffffcf700000314f1150000001dfaffdd500000114f00000015f9afcd700000111f350000000db7ffdfb00000313f41450000000dbfffdeb00000313f0000000de77b9eb00000112f100000001fffedfc00000213f00000004ffffdfd00000314f500000005dbffdfd00000311f4412200000005fbf7cfd00000012f44100000004ffffddd00000314f4500000004ffffdf500000314f300000000ffffdfc00000314f00000000cf33cc400000112f3200000001fdffdfa00000014f313000000008001044000002000000016d7adaa00000122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r49_27 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,49),(2,29)] 0 27 33
      0x33334000007bdef7adef00000112f3331000007fcffdf5ff00000113f2000007fdffef1ff00000214f33000007bdef4b5ef00000112f333000007fdbfff9ff00000114f32000007fd7bff9ff00000113f33000007fdffff1ff00000114f4300000005ffff9fd00000114f000006adab7b16d00000112f33333000003bdef7bcef00000112f41441000001edfff7d7800000013f1000001f5fffbd7c00000013f1000001f9ffff57e00000014f2000001fcffff57f00000013f000000401084010000000000001bd6f7bd6f00000321f12000001fcdfffd7f00000314f11111112000001fcffdfd7f00000314f45000001bdfff7d7f00000014f2000001f5fffbd7f00000013f42000001fcfffed7f00000314f411110000007dfbffd5f00000013f441500000005bfffd7d00000313f400 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r49_33 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,49),(2,29)] 0 33 39
      0x32000007edffbfdf800000010f3000005f5ffbfdfc00000114f111113000007bdffb7dff00000014f3000005fdffbbdff00000114f1122120000036529b294d00000014f00000000108401000000100000001ef5bdee00000222f000007fdffdfdfe00000116f33000007fdbfefdf700000111f3000001ddffefd7f00000113f2000000401084010000000000007adaf6bd6d00000122f3333000007fdf7f7dfe00000215f33000007fdffb7dfe00000215f3000007bdfff3dff00000114f4000003fdfff79ff00000110f20000073de7339ef00000112f3334000005fddffbdff00000110f32000005fdfefbdff00000110f2000007ddff7bdff00000114f2000007fdfff9dbf00000210f3000003fdfffb8ff00000214f420000039dce79cee00000112f3000005fdfffd90000000214f31000007f5fffd9fc00000214f3000007ed7ffddff00000114f33000007fdfdfddfb00000014f333000007edfffcdff00000114f430000003cfffddef00000314f2000005b56d78dab00000112f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r49_39 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,49),(2,29)] 0 39 47
      0x333000007fdbeffdff00000113f333000007edbffddff00000014f4000003bdae79def00000112f100000001dfffdbe00000210f000007fddfffdfe00000116f333000007fcefffdff00000014f3000007fdcfffddf00000114f42000003fdef7fdfe00000014f340000007defffddf00000114f350000001defffd7700000113f400000798cf7bcc600000112f223000007fde7ffddf00000014f32000007fdf7ff5fe00000110f210000001df7fedf700000213f000000008004002000000000004fd67eb1f500000121f000000401084010000000000007bdeb7bdef00000122f23332000007bdfddfcff00000111f30000077dfdefdff00000014f30000003dfdffdef00000113f000007bded4bdef00000112f2332000007fdfebfdfd00000114f234000007bdee33def00000112f3000003fdff7f80000000214f3000007fcff7fdff00000014f33000005fdff3fdff00000014f33000007edff7ddff00000014f34000000040108020000000000003b8ee31dc700000122f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r49_47 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 1 [(3,49),(2,29)] 0 47 59
      0x24000005f5fffed0000000014f000005fdfffed0000000114f2223000007ddfffedf000000114f3000007edffffdb800000110f23000007f9ffffdbe00000110f3000007bcffff9e000000214f3000007fcdfffdff00000114f3000007fcefff9ff00000214f33000003fcffffcff00000114f400000000ffffdfe00000114f0000079ccf7bcee00000112f3332000007fd7bffdf700000014f333000007f97fff5ff00000014f3000006bd6b7b5ef00000112f = true := by decide +kernel

private theorem seed49 : checkOwnerSeed 30 49 = true := by
  have h : Free.Cover 30 ([(3,49),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r49_0) (Cheap.HC.of r49_27)) (Cheap.HC.app (Cheap.HC.of r49_33) (Cheap.HC.app (Cheap.HC.of r49_39) (Cheap.HC.of r49_47)))) (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r50_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,50),(2,29)] 0 0 30
      0x10000037bff7fcc000000211f1122000003f9ffefcf600000012f20000037b6fefcde00000015f311000001f3bffed7e00000015f31000000ebff7fdbe00000012f411111111112400000072aa8ed5400000015f1100000003ffdfdec00000112f0000001008020000000020000002bf6fddec00000025f1200000003ffffdf400000310f1141411411111111120000001beffddf200000011f1111141110000000bfbffdf200000312f4502410000000afbf7dfa00000012f1100000001304006000000000000002cfbb59c00000225f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r50_30 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,50),(2,29)] 0 30 45
      0x2000007fbefffdde00000015f000004210042108000001000003daf7bdcf600000023f20000077bfbffdfe00000012f2000007fbf5ffdfa00000114f3000007fbfdff9fc00000215f3000000fbfdffdba00000114f100000003fdffcfc00000111f000000000480900000000000007fbf17f0bc00000121f22000007dbfeffd7e00000012f2000007fbff7fcfe00000011f1212000007fbdfdfdee00000112f1114000006fb9bdfd3600000015f20000077bffefdfe00000015f3323000007bbbff7dfe00000114f4000000102000810000001000007ebdfb75ee00000023f3000007bbfff5dfe00000114f10000000021004000000030000007bdef79de00000122f2000003f29fb4dda00000012f11000003fbff7dc0000000211f121000007f3fefddfc00000011f111111124000003a1f6749ec00000015f30000077bfffedfe00000010f31000007dbfbff5fe00000011f121000006fb77ff9fe00000112f114000007f96fff8de00000015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r50_45 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,50),(2,29)] 0 45 55
      0x11000007bbfdf7de000000015f310000075bffdfdc000000211f10000008000084200000010000075bdef79d000000222f2000003dbff7fdf000000014f41000005dbf7efdf000000013f241220000075bdef79d000000212f5000003dbffffc7000000210f0000055bdf67cf000000111f22000007ebffdfde800000112f41434000007f2ffb7dd800000012f100000779ffefdc000000112f11200000778ffef9fe00000015f21000003faff7fdfe00000015f25000007eb7fffde800000110f1221000001fb7fffc7e00000114f4000005eb7bded7a00000013f550000001bbff7de600000110f000007fbbfffdf600000010f4440000067bdffbdc000000111f123000003f3dffedfc00000112f1111122000007f9dfefdf600000012f1113000003ebdfffcfe00000310f444000005615aac8b400000015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r50_55 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,50),(2,29)] 0 55 59
      0x13000003fbfb7fc0000000111f21000006fbffff58000000115f30000077bffefdc000000015f20000077bdfefd8000000016f = true := by decide +kernel

private theorem seed50 : checkOwnerSeed 30 50 = true := by
  have h : Free.Cover 30 ([(3,50),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r50_0) (Cheap.HC.of r50_30)) (Cheap.HC.app (Cheap.HC.of r50_45) (Cheap.HC.of r50_55))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r51_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,51),(2,29)] 0 0 28
      0x100000177feffd4000000311f1000000108421000000003000001c77bded7000000123f1111000001f7bffdd7c00000012f11111100000004a280944000002000001001d2103800000025f21000000020010008000002000000e5ff6fdb400000022f4100000040108401000000100000035ef7bdcc00000023f12200000037fdffcdc00000012f111100000077f7ff9dc00000012f100000061ecfd1d800000015f11100000037dffedec00000012f1100000037f7fedec00000011f200000037fbdfdec00000312f1111100000032c7c758c00000215f1111000000042040840000002000000135bbe4b400000025f100000001400008000000000000006bffed7800000225f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r51_28 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,51),(2,29)] 0 28 42
      0x122000007e7fddf9fc00000111f2000006f7fddfdf800000015f100000042100401000000200000795ef7bde000000323f222000007d7bf7eddc00000014f12300000773ffdfdc000000112f000004010842100000001000003d6f79dcf000000023f111400000657f7cbdec00000015f2100000017feefdf400000311f000007f5ffefdf400000012f214000007b7eff7ddc00000015f2000007d7fffbdfc00000015f1000007b7bffdde000000112f2000007f5bffddfc00000112f3000007f7effdddc00000014f2000007f7bf7ddfc00000112f12000001846318c60000000000006318c6118c00000123f2214000000020010008000002000003f5dfaedd400000022f123000007f3ffdf5ec00000012f00000004a000140000002000006f35fdf4bc00000025f100000777feff9c000000211f22222000001425294850000000000006318c6318c00000123f1000000808010000000002000003767fefcfc00000025f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r51_42 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,51),(2,29)] 0 42 50
      0x112000007f1ffefdf400000112f111412000007f5ffef5f400000112f212000003f5ffefcf400000112f11100000035ef7bdec00000113f4000007e173fd0e400000015f12400000066ffffddc00000310f4000007f6ffb7dd800000012f2122000007e77f7fdbc00000012f124000003f73f7ec7c00000015f2000007f7bffddfc00000012f3414141113000007f5dfefdf400000012f111132000007b7d7fedfc00000011f122000003f7ddfedfc00000112f11111141111441444100000007dffedf800000112f50133000004f7f7ff90000000112f12000005f7f7bfdec00000015f4000007f7fbffdf400000015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r51_50 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,51),(2,29)] 0 50 59
      0x1000003f7ffbfc0000000112f4000005d7ffffc0000000210f1000005f7fffed0000000214f000005d7fefed0000000111f13000006f7f7ff98000000012f100000777feff9c000000311f200000777ffff98000000016f100000737feffdc000000211f11111000001a7ffffd6000000310f00000737bbe7d6000000015f114000007c7ff7fdb000000012f11111100000142182843000000200000284e1519c000000025f000002008421080000001000005e77bded7800000023f12000007f2ffff5fc00000015f = true := by decide +kernel

private theorem seed51 : checkOwnerSeed 30 51 = true := by
  have h : Free.Cover 30 ([(3,51),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r51_0) (Cheap.HC.of r51_28)) (Cheap.HC.app (Cheap.HC.of r51_42) (Cheap.HC.of r51_50))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r52_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,52),(2,29)] 0 0 34
      0x000006effffdd8000000110f1122000003efdffcdf800000012f11112230000006fbffddd800000112f1000006ed47dd88800000015f32000003efdffedf800000012f32000005efefff5f800000012f000002008421080000000000005ef7bde97800000123f32000003edffffcf800000310f1211142000001aded6f4b000000012f33110000000400200100000020000014bfadfd6800000022f141000000eedeffdb800000015f44111111411120000006ffdff9d800000011f111111110000006feffddd800000011f11110000006fffffd5800000310f11450110000002bffdfde800000012f110000000260130000000020000000d8fec5f000000022f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r52_34 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,52),(2,29)] 0 34 54
      0x000006cfffffd8000000210f2000007cefffddf000000214f1220000078ffdffcf000000011f11000007cfffff9f000000210f000003cfffffcf000000210f000006ceec7f8f000000111f1000007e7feffdf800000011f2000007ebffffd7800000010f111114000003042260c40000002000004e8d09f1a000000025f000004200842108000001000003cef7bdcf000000023f312000005ef7fbfcf800000015f2000002001000800000002000005efaffd5f800000022f000005efdfffd0000000210f411111133000003efdffcdf800000112f4440000052f5ba5cb000000015f12000007eff7ffde800000015f12000007effdff9f800000011f12000003efff7fdf800000015f113000006eeffdfdf800000114f43000006efffd7df800000114f42000007eabfd5de800000012f12000007affff7df800000015f1 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r52_54 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,52),(2,29)] 0 54 59
      0x1000003efff7fc0000000015f1000005effffdd0000000115f11000006effdff98000000211f000000400200100000001000006aff5ff88000000022f10000006fffffd8000000310f0000076fff7fd8000000112f000002008421080000000000005af7bded6000000123f = true := by decide +kernel

private theorem seed52 : checkOwnerSeed 30 52 = true := by
  have h : Free.Cover 30 ([(3,52),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r52_0) (Cheap.HC.app (Cheap.HC.of r52_34) (Cheap.HC.of r52_54))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r53_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,53),(2,29)] 0 0 37
      0x12000007defff7dd000000010f000007defff7df000000012f000007dffffbdf000000015f1111110000068ffed5df000000015f2421000003df5ffadf000000012f221000005ddefff5f000000112f1000002100042000000002000005c9ffbd1f000000025f000007dfffff9f000000010f1000003df7fffcf000000015f110000008200504000000020000015dbeaf97000000025f41000000cffffddb000000014f11000000ddffff9b000000014f000000deffffdb000000014f1000000dfdfffdb000000014f1111111210000005feffddb000000011f410000009ff7fedb000000011f11200000044922491000000212f411411120000001ee1f7dc000000015f411110000001f75bfce000000015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r53_37 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,53),(2,29)] 0 37 55
      0x20000079fffffdc000000016f000007cfffffdf000000010f12000007d7ffbfdd000000012f111111111410000069bacd755000000015f21111121000005ddbcbb97000000015f000007deffffdf000000015f111131000006df77ff9f000000012f1000007d97bff0f000000015f115000001dfbff7d6000000111f000007debfffd7000000015f33000002dfdffed8000000112f310000065fdffbdc000000111f11111133000003dfdffe5f000000112f400000653dece5b000000015f11120000075ff7efde000000015f110000004080020400000010000079f7cfddb000000024f000007dff8ffdf000000016f12000003dfff7fdf000000015f112411130000005ffbdfdd000000312f000002cfef5ddd000000015f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r53_55 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,53),(2,29)] 0 55 59
      0x4111110000035bff6b40000000015f000001dfffffc0000000015f1111111141000001df7fefd0000000011f11100000143f92c50000000015f11114000006dfb5dfd0000000015f1111110000005fffffd8000000115f0000075bceef58000000015f = true := by decide +kernel

private theorem seed53 : checkOwnerSeed 30 53 = true := by
  have h : Free.Cover 30 ([(3,53),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r53_0) (Cheap.HC.app (Cheap.HC.of r53_37) (Cheap.HC.of r53_55))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r54_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,54),(2,29)] 0 0 45
      0x22000005bfefff5e000000012f1000007bef7ffde000000015f132220000073efdfbd6000000014f220000079ffeffd6000000012f22220000079fbf7edc000000014f22000007b7ffbfdc000000012f1000003beffdfc0000000111f211000000021084000000001000001bdef5bd6000000223f000002bfbf5fd6000000015f1000007bffff7de000000015f20000079ffffbde000000015f1000006bdfffdde000000110f11000002011008800000002000005bcafe55e000000022f000000021084000000000000007bdef7ade000000123f0000079fffff5e000000110f211000005bbf7ef5e000000014f11140000079aeffb5c000000015f12000003bffdffce000000012f1000000bffff7d0000000214f10000013ffff7d4000000214f11000001bfdffed6000000011f0000003ff7fed6000000111f33000000beffdfda000000011f110000003ffdffdc000000115f11100000004a8009400000020000003345b648000000025f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r54_45 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,54),(2,29)] 0 45 59
      0x000000008102000000000000003bf7efdc0000000124f000000008102000000000000005bf7efdd0000000124f140000063feffdd8000000011f1110000063fefcfd8000000015f10000053fffff50000000210f110000053ff7fedc000000111f140000059ffbff50000000111f1120000079f7ffbde000000012f1111114000005963fb2c6000000015f000007afffffde000000010f11000000020805000000000000007b5f67ade000000121f2000007bbffffd6000000010f3000007bddfffda000000110f124000007bdddff9a000000015f2120000073efbf7de000000012f2000007bf7fffce000000015f133000007afdfbf5e000000013f3000007bbdfffda000000114f000000021084000000001000007bccf7bde000000222f0000008100040800000010000073eddfbd6000000023f1111000003bf5fffce000000014f100000282141080000000000000528c9474a000000122f = true := by decide +kernel

private theorem seed54 : checkOwnerSeed 30 54 = true := by
  have h : Free.Cover 30 ([(3,54),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r54_0) (Cheap.HC.of r54_45)) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r55_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,55),(2,29)] 0 0 37
      0x10000077fefefdc000000015f210000073ffef7dc000000015f210000077f7bfbdc000000012f120000067ffdfddc000000110f410000076ffceddc000000015f2212220000056f7bded4000000013f4111111111000005727bae4c000000015f220000077f7ffb9c000000012f10000077d7fff8c000000015f0000017fffffc0000000015f11110000035ffbff4c000000011f1100000377feffcc000000011f111114111111120000037bffdfcc000000012f111110000037fdffecc000000012f0000004210840000000000000033def7b4c000000323f14450110000016ffdff94000000011f1111110000016e3bfdc4000000015f0000007fffffd8000000016f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r55_37 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,55),(2,29)] 0 37 53
      0x120000076fff7fd8000000012f100000775feffdc000000111f200000777dfbfdc000000112f121100000775dfee98000000015f4240000077bdfff58000000015f2130000077dfdffd8000000110f30000077dffdfd8000000110f10000001c000380000000200000661eddc1c000000025f0000077effffdc000000015f110000000401084000000000000057bdef790000000123f111111120000056ddabd98000000015f1110000077febffdc000000015f11110000067fbddfd4000000015f120000037fff7fdc000000015f20000057fffbfdc000000015f3330000077bffdfd4000000010f0000077effdfdc000000014f11220000067ff7df9c000000011f110000077fffcbdc000000214f21120000073f7eddd8000000013f20000004020811000000010000023a4748c8000000021f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r55_53 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,55),(2,29)] 0 53 59
      0x410000037fdffec0000000012f210000055ffbffd0000000212f111111140000057bff7fc0000000011f11110000017fffffc0000000115f0000014c373980000000015f4420000067ff9dfd8000000015f20000073ffff7dc000000015f111111112110000034ce5799c000000015f = true := by decide +kernel

private theorem seed55 : checkOwnerSeed 30 55 = true := by
  have h : Free.Cover 30 ([(3,55),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r55_0) (Cheap.HC.app (Cheap.HC.of r55_37) (Cheap.HC.of r55_53))) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r56_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 0 [(3,56),(2,29)] 0 0 35
      0x2000006f77ffbd8000000113f2000006f7ffbbd8000000113f000006ff7fbbd8000000011f10000067bfffdd8000000113f2000006ebfffdd8000000113f1000006efbffdd8000000114f0000066fbffdd8000000011f1000002ffff7ec0000000213f2000002ffdffed8000000011f21000006fbbfff58000000114f1000006fbefff58000000114f2000006dffbff58000000010f000004ffabff58000000011f2000006fff7ff98000000011f0000000c0180000000002000002b3fe7fc8000000120f2000002ffddffc8000000113f1000002ffdfefc8000000113f1000002ffdfff48000000113f000002bffdef48000000011f1000000bfbfffd0000000114f1000000dfefffd0000000113f000000ffbfffd0000000114f000000fff7ffd0000000115f21000000ffeffdd0000000113f0000009fb6fdd0000000011f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r56_35 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 0 [(3,56),(2,29)] 0 35 48
      0x2000006ff7ffbd8000000011f13000006bfbeffd0000000114f000006ffbffdd8000000113f000006bfbffdd8000000011f22223000006dfdffbd8000000110f22222222222223000006ffdfbfc8000000113f2222233000006bfd7fed8000000010f22221022000004ffefff58000000011f2000006fff7ff98000000011f20000067ffbffd8000000011f3000002bffdffd8000000113f2000006bffdffc8000000011f22000006dffeffd0000000011f211000002fef77fd8000000015f23000004ffdfbfd8000000114f000006f7dfbfd8000000011f222222233000006fbff5fc8000000010f222222223000006fefddfd8000000110f222222222222102000006fdffefd8000000011f2000006fefff7d8000000011f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r56_48 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 0 [(3,56),(2,29)] 0 48 57
      0x20000067ffbbfd8000000113f310000063ff7fed8000000010f0000067ffbfed8000000011f22000006bffdffc8000000011f222222223000006deffdfd8000000010f22222223000006d7feffd8000000010f222222221000006dffffb58000000114f21000002dffffbc8000000114f11000000dffefbd0000000114f102000006efff7fd8000000011f3000006f7febfd8000000110f000006f7ffbfd8000000011f3000006faffdfd8000000010f000006fbffdfd8000000011f1000006fcffff98000000114f33000006fdffafd0000000110f000006fdffff98000000114f000006fcffef98000000011f2000006fefff7d8000000011f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r56_57 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 0 [(3,56),(2,29)] 0 57 59
      0x241000002bff7fec0000000010f000002ffdffec0000000011f112000004dfcfff50000000110f000004ffff7fd0000000213f000004ffffdfd0000000214f2000000020408100000000000004fdfbf3c0000000222f1000004fff7ff90000000210f000004ffdf4b90000000110f = true := by decide +kernel

private theorem seed56 : checkOwnerSeed 30 56 = true := by
  have h : Free.Cover 30 ([(3,56),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.of r56_0) (Cheap.HC.of r56_35)) (Cheap.HC.app (Cheap.HC.of r56_48) (Cheap.HC.of r56_57))) (Cheap.CC.zero (q := 23) (rest := [11,13,5,7,17,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r57_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,57),(2,29)] 0 0 45
      0x122000005fbf7efd0000000014f122000005bffdffc0000000012f1000005efff7fd0000000010f000005efff7fd0000000012f13000001fbffdfc0000000112f211110000007ff74fd0000000015f1121000001bfff77d0000000015f000005fffffbd0000000010f000004fffffdd0000000110f10000057fffedd0000000014f1000004dffffdd0000000110f000001004210800000001000004f7bded50000000022f11111111410000045722b910000000012f114000005f77ffec0000000015f111000005bfffdf50000000110f000005fbefdf50000000012f1110000057ffbff90000000012f10000008421080000000000000055bdef790000000123f111111122000004ffd7ff90000000112f11111111000005fbffdf90000000012f111411450000001ffffffc0000000016f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r57_45 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,57),(2,29)] 0 45 59
      0x14000001bffdffc0000000012f11000001dffd7bc0000000015f11110000057feeefd0000000015f1000005bffff7d0000000015f11111411000005deffdfd0000000011f11110000049717d2c0000000015f1000005efff7fd0000000012f2000005f7fffed0000000015f2000005fbffff50000000015f2000005fdffff90000000015f112000005ffbffdd0000000012f111121111111211111211424131000004ffdffb50000000111f313000005efdfbf10000000114f450 = true := by decide +kernel

private theorem seed57 : checkOwnerSeed 30 57 = true := by
  have h : Free.Cover 30 ([(3,57),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r57_0) (Cheap.HC.of r57_45)) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

set_option maxHeartbeats 10000000 in
private theorem r58_0 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,58),(2,29)] 0 0 57
      0x22000002dff7ff80000000112f2000002efff7fc0000000012f21000002ffdffbc0000000011f000002dfff5bc0000000015f1111100000108421000000000100000277bdef40000000023f0000017bff2f40000000015f2000003bffff7c0000000015f111112000003dffedfc0000000112f2000000df7b9bc0000000015f11000003f7ffbfc0000000012f2000003fbffff40000000015f1000003fdffff80000000015f112000003ffbffdc0000000012f000000210842000000000000003ded7bdc0000000123f11132000003effdff80000000011f1000003fbff7fc0000000011f000000421004000000000000003bdef7b40000000123f000003fbff7f40000000015f1000000210842000000000000003def79dc0000000123f1000003fdffefc0000000012f21000003bffbf7c0000000015f211000002fffff9c0000000010f000003ff3ff9c0000000012f1112000002ffdffdc0000000110f141000002fffffcc0000000110f000003eb9f5cc0000000012f1000003f7fffec0000000015f1111000001084210000000000000002d7bdef40000000123f11111112000003ffdffe40000000012f11111111111111501111000002f7f7bf80000000012f = true := by decide +kernel

set_option maxHeartbeats 10000000 in
private theorem r58_57 :
    Cheap.hRange 30 7 [23,11,13,5,7,17,19,29] 5 [(3,58),(2,29)] 0 57 59
      0x11111000001ffdffec0000000012f000001f777bec0000000015f = true := by decide +kernel

private theorem seed58 : checkOwnerSeed 30 58 = true := by
  have h : Free.Cover 30 ([(3,58),(2,29)].map (Fast.decS 30)) [23,11,13,5,7,17,19,29] :=
    Cheap.node_cover (Cheap.HC.app (Cheap.HC.of r58_0) (Cheap.HC.of r58_57)) (Cheap.CC.zero (q := 17) (rest := [23,11,13,5,7,19,29]) (by decide))
  rw [Free.seed_map] at h
  exact Free.cover_seed remaining (by decide) h

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H2_R1.H4 := by
  intro i hi hlo
  interval_cases i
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
