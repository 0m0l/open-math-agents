import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R2

-- Step oeis-a325480.R1.H3.R2.H3.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a325480.R1.H3.R2.H3.R1.H1.R2
-- Credit: @edjez
-- H1 := ∀ i < 11, A325480Modular.checkOwnerSeed 36 i = true
-- The certificate checkers and their soundness proofs (namespaces Cert, Fast, Free, Cheap) are copied
-- from @adammcarter: Cert from the merged proofs/oeis-a325480.R1.H3.R2.H1.lean (PR 225442), and
-- Fast, Free and Cheap from PR 227235 (proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225442
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227235
-- The certificates below were generated for width-36 seeds 0 to 10 (fail-first prime order, class kills).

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

theorem r36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide


set_option maxHeartbeats 0 in
theorem s0c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,0),(2,35)] 0 0 71 0x1111000000000003fefd7fde015f1000000000005ef5bdef610000000000057bdef7bc023f1000000000004f3bdef780000000000005ef7bde76123f000000000005efdfbf7e114f00000000000094a5294a2000000000004ef7bdef6023f11111000000000004bffe97fe015f1111110000000000073def7bde313f100000000000773def7bc100000000000677bdef7a023f1112200000000000777ffbffc012f1111100000000000523f3a47e015f111112000000000007bdef7bde012f2000000000007bf7dfbee012f111000000000007dff6fbfe015f11000000000005f7fffefe114f2000000000007f77ffbfe011f2000000000007f7bffff6014f1112000000000007f7ffbffc011f2000000000007f7fff6fe114f000000000006739ce7380000000000007b5ef7b5e222f2000000000006b6b9e75a1000000000007b1ef7bdc222f000000000005f71e375e111f121000000000007f9ffff3e015f1000000000006308c63181000000000003def7bdee023f112000000000007ff7ffff6110f3000000000007ff7ffbfa112f000000000007ff1fffe2015f11330000000000077feffdfe011f111000000000007eff5fdfe015f3333000000000003f7ebdfbe014f000000000007ffebfffe016f22000000000007bffdffee012f12122000000000007dfbf7efc014f12212000000000003f7efdfbe014f1111000000000007bfdff7fa015f2000000000005fffffbfe010f1000000000007ffbffdfe012f212112000000000005ef7bdef6013f411000000000007f3fffe7e015f300000000000184631886200000000000773def7bc123f3000000000007b7ffffbc016f1111212000000000007efdf7fda012f1000000000003eef77dde015f411111000000000005bdef7bce213f312211000000000003def7bdee013f1330000000000055fefbfea016f11411154000000000001bdef79d6212f2000000000007ff7fffe6014f2000000000007ffbffdf6011f1122000000000007fbffd7f6211f000000000007bdef7b562000000000006f7bdef72022f000000000005ff1ef776111f411110000000000075fdfebfa015f000000000005bdef7bdc2000000000005ef7bdef4022f212212000000000003f7efdfbc013f211000000000001d28e9474100000000000523e91f48022f = true := by
  decide +kernel

theorem seed0 : checkOwnerSeed 36 0 = true := by
  have h := Cheap.node_cover (Cheap.HC.of s0c1)
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,0),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s1c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,1),(2,35)] 0 0 23 0x2000000000017ffbffdfd012f1111110000000000135ef7bded10000000000077bd6f7bd023f1133000000000016eff7ffbd112f0000000000067394e7390000000000013d6f7bded123f11111111122000000000017dff6fff5012f111133000000000016fef7f7fd012f000000000016b5a56b580000000000013def7b9ed123f1131000000000015ffe7ff7d012f11131000000000017dff6fff5012f31000000000017eff77ff9012f31000000000007fbf7dffc012f50220000000000177ffbffdd012f1122000000000017efff7ff9012f2000000000017f7ffbffd012f22000000000017fbffdffc012f2000000000017fdffeffd012f000000000011ce7394e500000000000057bdef7bd123f21110000000000077bd6f7bd1000000000013def7b5ed023f1131000000000017dffef7f5012f2000000000015bba7b774015f31000000000005ff7ffbfd112f2112000000000007ff7ffbfd112f11221000000000007ff7fdbfd112f21000000000007ff7ffafd112f231000000000007ff7ffbf5112f2000000000015ad6b5ad4013f11000000000017efeffdfd015f2000000000017f7fffefd015f13112000000000013f7efdf3d013f12111111113000000000017af5ebd78113f000000000016f7bdef79013f2211120000000000077bdef7bd013f12122000000000016fff7ff9d012f11000000000017bdef7bd81000000000016f7bdef59023f1000000000017eed3fdd8015f22000000000017ffbffded012f21112000000000013def7bded113f000000000015ffbffded016f111121000000000015ef7bdef5013f000000000004294a52942000000000016f7bdef71023f11000000000005094a52942000000000012d6b5ad61023f100000000001394e739c43000000000014e739ce71023f111111111111000000000015ef7bd6f510000000000077bdef7b5023f1122111000000000015ef7bdef5013f111111111000000000005294a529400000000000039ce739c4323f00000000000404808090215f111212000000000016fdf7ffb9012f1000000000006318c63103000000000005294a52902000000000014e739ce71133f000000000005294a52902000000000006f7bdef78123f000000000017fe97ffd0015f211120000000000077bdef7bc013f2000000000007ff7ffbfc012f12000000000007bdef7b5c1000000000006f7bdef78023f1000000000007fb67ff6c015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s1c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,1),(2,35)] 0 23 71 0x11212000000000006fdf7ffbc012f111111110000000000077bdef7b4113f000000000005ffb5bff4015f1111112121000000000013def7bded013f100000000000339ce739c0000000000013def7b5ed123f1000000000013ffbffdfd012f1111000000000013acd77598015f11111000000000005ffddbff9015f22000000000012ffdffefd012f2222000000000012f7efdfbd014f1111111000000000016f7bdef79013f000000000016ffcedff9015f20000000000037bdef7bd10000000000135ef7bded023f11111111111220000000000176fff7ff9012f12211120000000000077bdef7bd013f110000000000077bdef73d100000000001677bdef79023f0000000000131ce739cc00000000000077bdef79d123f10000000000010ac82159015f3000000000016b5ad6b1810000000000073bdef7bd023f000000000017afffffbd016f111112000000000012dffb5bfd015f000000000006639ce7380000000000005ad6b5ad4123f000000000014e739ce7110000000000066bdef7bd223f11000000000017edfdffbd111f112000000000017edffeffd012f000000000015ad6b5a541000000000006639ce739023f000000000015ef7bdeb510000000000076bdef7bd023f000000000014e739ce7110000000000076bdef7b5223f000000000006edeeef35016f000000000006f7bdef78100000000000773def7bc023f11111111114000000000002b77c56ed015f2221220000000000077bdef7bd013f2000000000017fdffffbd015f112000000000017f6fffedd015f24142000000000007bf7df7ed015f = true := by
  decide +kernel

theorem seed1 : checkOwnerSeed 36 1 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s1c1).app (Cheap.HC.of s1c2))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,1),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s2c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,2),(2,35)] 0 0 32 0x111111111114100000000001046318c6320000000000277bdef7b1123f100000000001137b326f2015f2112000000000017bf7efdfb114f0000000000238ef7bdc210000000000275bdef7b8022f000000000014d7bcef7b2000000000031def33deb122f22000000000017defff7fb011f21000000000037cf7f7ffb211f2000000000036dfffdffb014f1000000000025de7fddfb111f221222000000000035ef7bdef3013f11112000000000037b5ef7bca3000000000016f7bdef6b123f000000000037e77efceb015f333000000000017fbff7feb011f112000000000037edff7ffb012f2000000000033fddf7fbb015f000000000004200842101000000000033def7bdeb023f2000000000037ff7fffeb015f2000000000037ffbffdfb012f122122200000000001084210842100000000002739ce7398023f11112000000000027bff5f7fa015f112222000000000017bf7efdfb014f2000000000037efff7ffb012f22000000000037f7ffbff9012f2000000000036ffffdffb015f20000000000377fffeffb015f00000000002779def7b91000000000037bdef73da022f122000000000027ff7ff3fb011f0000000000277bdaf7b91000000000035ef7bd6f3022f22000000000037bffdf7eb011f11000000000016f7bde57b20000000000277bdef5b9122f0000000000108421004200000000000277bdef739122f000000000016e7bde77120000000000077bdef7b9122f000000000037fc78d579111f0000000000025294a1291000000000037bdef7bda023f2000000000037effffdfb015f0000000000074a3a50d21000000000030ffc7fe3b022f111111000000000006318c631020000000000214a529421000000000001294a52942133f0000000000376bbfed73015f0000000000214a5294a10000000000016f7bdef3b123f11111000000000027bdef7bda113f410000000000025294a50920000000000373def7bda123f111111111141110000000000242c7c858b015f000000000032def7bdeb1000000000016f7bdef6b023f1111110000000000214a5294a10000000000016f7bdef63223f1000000000036ef37dde2015f1000000000037fdffeff3011f2000000000037fefffff1010f2000000000037ff7fffe3014f121000000000036fffedff3014f0000000000235ad6b5a10000000000016f7bded73222f0000000000056b5ad6b10000000000016f7bdef71222f000000000037fc7bddf1111f0000000000018c6318c030000000000077bdef7b8023f1111111000000000003f7e97ef9015f111000000000000c6318c622000000000007bdef7bd2123f000000000007ffb5fff2015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s2c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,2),(2,35)] 0 32 71 0x35ad6b5a8000000000001677bdef78123f1111000000000016f7bdef681000000000013def7bde8023f0000000000177f7aefe8015f000000000004e739ce720000000000026bdef7bda323f1111110000000000214a5294a00000000000027bdef7bd2323f1000000000026ff2ddfe0015f000000000013def7bde81000000000012f7bdef78023f1000000000033d6f7bdeb1000000000012f7bdef7b023f111211000000000003f7e97ef9015f11141000000000035fdf7bfba015f000000000014c739ce7310000000000225ad6b5a90000000000012d6b5ad6b233f3331123111300000000000294a5294a0000000000004e739ce72123f000000000036d3bafff2016f = true := by
  decide +kernel

theorem seed2 : checkOwnerSeed 36 2 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s2c1).app (Cheap.HC.of s2c2))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,2),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s3c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,3),(2,35)] 0 0 19 0x2000000000035cf7bdef71000000000073def3bde7022f120000000000775ffaffd7012f12000000000077dffefff7012f2112000000000077efbf7df3012f2111000000000075ff9fbff3015f311111000000000015ef7bdef4113f21000000000056fffbdff7015f000000000014c739ce7310000000000635ad6a5a5023f0000000000318c4308c630000000000677bdee7b5023f3000000000007fdffeff6112f000000000077dfdfeff6016f000000000014a529425000000000000277bdef7b0123f1121122000000000076fff7f7b7012f1111200000000003536f7a6d6015f121000000000046739ce3310000000000077bdef73d6123f0000000000779fbff3f7015f1231110000000000367efdf9f7014f1111111111311110000000000425294a52110000000000739ce739c6023f000000000075297fa527015f0000000000677bdef6b500000000000356f7bdef7123f21100000000007777bfeef7015f111111110000000000006318c63110000000000635ad6b525023f0000000000635ad6b5250000000000056d7bdef73123f111111000000000077bdef79563000000000056f7bded73123f000000000073cbbe7977015f000000000034fef79f900000000000037bd3ff7a0125f113213000000000046318c631030000000000256b5ad6b5123f111000000000057effbfdb7015f000000000016b5ad6b1200000000000256b5ad6b1123f0000000000377ffffdb3016f11111111111120000000000677bdef795013f000000000066fcfddf97015f000000000056a5ad6b423000000000031ce739ce7023f2111000000000017bdef7bc43000000000013def7bde5123f000000000077ef2ffde5015f1000000000033bdef7bd23000000000012f7bdef73123f000000000035ad6b5ad20000000000014f7bdef73123f1111111000000000021bf9d37f3015f1111000000000012d6b5ad6100000000000077bdef735123f000000000017fbaeff75015f1111121000000000007bdef7bd6013f11111141111111111000000000007bdef7bd410000000000077bdef7b4023f0000000000053280a650015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s3c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,3),(2,35)] 0 19 33 0x12000000000076ffbffdf7012f12000000000076fff7ffb7012f11000000000004294a52940000000000006f7bdef72123f000000000036ffa7dff4015f2111220000000000773ffdffe7012f1210000000000577efff7f7012f0000000000152d6b5ad430000000000077bdef7b5123f0000000000673fade7f5015f000000000073bdef7bd610000000000739ef7bde7023f1131330000000000042108421000000000000731ce739c6123f000000000056a5ad6b5210000000000318c6318c63000000000014a739ce73033f14000000000077b7f7fef7111f1000000000077bf7ff7f7115f1000000000077bffefff7015f2132000000000077afdfbf76014f11312000000000077bdef7bd6113f0000000000339ce739c21000000000016b7bdef73023f2000000000073273ebfd1016f0000000000405294a52110000000000358d6b5ad6323f1111000000000075df7fbbe7015f4112000000000076efbfddf7015f113311133000000000046f7bdef72113f1000000000035a56b5ad60000000000054f7bdef73123f11111111111122000000000076f7f7ffb7012f111111221122000000000056f7bdef73013f000000000031846310c63000000000056f7bde773123f11000000000025635ad6b50000000000056f7bdee73123f2100000000006731ce73940000000000056f7bdef53123f000000000035a56b5ac63000000000052d6b5ad63023f3000000000037f7ffffe3110f2000000000006f7bdef721000000000007b5ef7bd6023f5012000000000077fbbfff77015f1000000000067fdffbff6111f12000000000067fdfdffb7015f22220000000000377efdfbf7014f1111121000000000077dd6ffba5015f1000000000056f7bdef531000000000077bdaf7bd6323f000000000077febfffd7015f12000000000077ffaffdf7012f2000000000077ffaffff5015f20000000000467394e73100000000000735ef7bde7123f111131000000000076ffd7fbf7011f120000000000375f76ebe6015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s3c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,3),(2,35)] 0 33 71 0x31ad6b5ad0300000000002318c631800000000000031ce739ce0133f41211000000000033dfb77bf0015f111122000000000056f7bdef70113f122000000000057dffefff4012f11000000000056ffdadff0015f0000000000635ad6b5a41000000000063bdef7bd6323f0000000000615ad6b5a41000000000065bdef7bd6323f1000000000046739ce73000000000000673def7bd6323f112000000000067f7ffbff4012f111111111000000000046739ce6301000000000025ef7bdef6023f0000000000639ce7394630000000000677bdef734123f000000000006b5ad6b5030000000000035ad6b5a4023f00000000004000a80014200000000002033050660025f0000000000637bdef7b40000000000063def7bde6123f11122000000000073efff7ff3012f1000000000061ffbd3ff7015f110000000000615ad6b5a500000000000759def7bd6323f111111111211122000000000075bdef7bd6013f1111115000000000075bdef7ad6313f000000000010c6318c631000000000014a5294a5200000000000719ce73946333f111000000000054d22b9a45015f = true := by
  decide +kernel

theorem seed3 : checkOwnerSeed 36 3 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s3c1).app ((Cheap.HC.of s3c2).app (Cheap.HC.of s3c3)))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,3),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s4c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 0 10 0x10000000000308c6318c610000000000d6f7bded6b023f1110000000000d6effbddef015f1111110000000000b5ef7bdec710000000000f7bdef7ace023f0000000000635ad6b4a52000000000035ef7bdee7123f20000000000f7d69ffac3015f41211110000000000846318c62010000000000d6b5ad6b48023f0000000000e77bdef72c00000000000e7bdef7b4e323f110000000000731ce7394e30000000000d677bdef6b123f1111230000000000f7bdef7b4e313f11111111111111111110000000000d6f7bdef4b10000000000f7bdef7b4e023f11111130000000000046318c6210000000000056b5ad6b42323f1400000000004402088041015f141110000000000739ce7398e00000000000e77bdeb7ad123f110000000000f4fdde9fab015f00000000006118c6318c10000000000b5ef7bdec7023f0000000000204a52948520000000000f6bdef7bce123f111110000000000f4beff97cf015f000000000046318c63000000000000053def7bde4223f11000000000056f7bdef630000000000072def7bde7223f0000000000677bdef7a500000000000735ef7bde7223f111000000000056f7bdef630000000000073d6f7bde7223f1000000000035ed7bdee71000000000073dcf7bde7223f22000000000067ff7ffbe7012f2000000000077ffbffde7012f111111111121111000000000073def7bde7013f12110000000000077bdef7a50000000000015ef7bdee5123f00000000004201084021215f111000000000031ce739c632000000000016f7bdef6b123f000000000016b5ad6b4810000000000077bdef7a9023f000000000037fbcfff69015f000000000006b5ad6b4830000000000077bdef7ac023f000000000002318c63081000000000011ce739ce5023f1111111111111000000000006318c630010000000000014a5294a520000000000139ce739c4333f000000000001bd2837a5015f21111000000000003def7bdee013f1211000000000006739ce7280000000000007bdef7b8e123f000000000007ddf6fbae015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s4c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 10 39 0x86739ce72800000000000a5ef7bdee0123f211111000000000033def7bde8013f11211110000000000a3edf57da8015f121110000000000d3f7efdfac013f111111120000000000d7bf7efd68113f10000000000846318c620000000000005294a52948123f110000000000214e739ce620000000000e739ce738c123f1111110000000000e17efd2fce015f2110000000000d3bffdffec212f11110000000000f2f7efdfaf113f311110000000000f2d7ffdaef014f1110000000000f3f7efdfaf013f312110000000000f3ffffefef010f10000000000f3ffff7def114f11110000000000f3f7efdf2f113f1000000000052d6b5ad6b013f111140000000000a5294a50841000000000071def7bdef223f10000000000d5eefbbdcf015f0000000000a46b5ad6a400000000000629ce739ce223f000000000030ce739ce700000000000d2f7bdef6b123f111110000000000729ce7394e20000000000d6f7bdef6b123f0000000000e2fbfc5f6f015f0000000000314e739ce000000000000a77bdef7a8122f100000000009425294a4000000000000535ef73dec222f0000000000e739ce738c00000000000635ef7bdee222f110000000000b40caf5a4630000000000715af7bded222f0000000000c6739ce729000000000007356f7bdef222f120000000000f77f7fffee010f12220000000000f76fdfbf6e013f120000000000f37fff7fef014f000000000085734f7fef111f10000000000f7bffdffef012f330000000000f7dffbff6f011f0000000000b5ad6b5ac60000000000073cef7bdef123f10000000000d6d7bdef6b1000000000073d6f7bdef023f110000000000e731ce738c00000000000d6f7bdeb6b123f1320000000000f7f7ffbeed112f0000000000f5c7ffb8ef015f120000000000f7fbfeff6f015f120000000000f7feffffcf015f220000000000e7ff7ffbef012f11220000000000f5ffefff6f012f0000000000d621e36b003000000000073ceb6bdef122f32130000000000f3bfd5feef011f330000000000b7fdf7efef011f311320000000000f6f7f7bead111f000000000005ad635ac60000000000003def7adee222f0000000000712e25c4a800000000000c7cbd46eee121f123110000000000f73ff9ffcf112f2220000000000b77efdfbe7014f0000000000f7fffeffef015f220000000000f7efff7feb012f1211111000000000073def79def213f0000000000c6f79dc76b0000000000073d6f79def223f22000000000077ffefdfed014f10000000000f7fdffdfaf014f0000000000f3f7efdfaf014f140000000000e57bdef7ad10000000000b5ef7bd6e7023f2111000000000075bfefb7ed015f12122200000000005294a5294a10000000000e739ce738c023f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s4c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,4),(2,35)] 0 39 71 0x12111120000000000425294a520100000000006739ce7380023f11111111111000000000073def7bd601000000000056f7bdef60023f000000000046739ce7200000000000073def7bda0123f00000000003731a6e620015f = true := by
  decide +kernel

theorem seed4 : checkOwnerSeed 36 4 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s4c1).app ((Cheap.HC.of s4c2).app (Cheap.HC.of s4c3)))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,4),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s5c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 0 15 0x321122000000000173def7bdcf013f220000000001f7bffdbfcf012f0000000001f7fefdbfdf016f3134410000000001b5f7fadfdf311f230000000001b5ef7bded7113f22222130000000001b7f7fe8fd7311f20000000000f7f7ff8fdd012f0000000001f4ffff9fdf015f22212220000000001d6f7bdef5b013f1110000000001204a52948510000000001d6f7bde75b023f111111111111000000000194e739c65300000000000e739ce539c323f100000000005294a5214a20000000001e77bdef59d123f40000000001214a52940510000000000f7bdef735e323f00000000005294a5210a20000000001a56b5ad69500000000000e739ce739c333f00000000005294a5214220000000000677bdef795123f20000000000d4209a8413015f1110000000001c6739ce31900000000000f7bdef73de123f0000000001f79ffef3df015f000000000131ce739cc000000000000a739ce7198323f10000000001739ef7bdcf10000000000f7bdef79de323f1110000000001f7ffb7fddf312f10000000001a56b5ad4950000000000173def7b5cf123f000000000077bdef79d63000000000073def7bdc7123f20000000001b6afb7d5d6015f1511000000000173dfdefed0112f230000000000421084200830000000001b5e77bded7123f0000000000739ce738ce00000000001b5ed7bded7123f0000000001b5ef79ded710000000001d6f7bdee5b023f0000000000e739ce729c00000000001b5ef7bdad7123f000000000153f5fdfadf016f0000000000739ce7394000000000000d6f7bdef40123f000000000095ad6b5a5430000000001d6f7bdef58023f0000000001c6f7bdef5a10000000001e77bdef71c023f2111220000000000f7bdef7b5e013f200000000006318c6310c20000000001d6f5bdef5b123f220000000001e7ff7ffb5f012f1110000000001c6739ce71900000000000f7bdef735e323f1100000000002318c631082000000000016f7bdef5b123f0000000000c7b959f70b015f1000000000131ce739c8700000000001e75bdef79d123f11000000000094a529421220000000001e77bdef79d023f10000000001f79dfef39f015f1111110000000000b5ef7bdec700000000000f7bdef7ace323f0000000000f5d77fbacf015f000000000031ce739cc00000000000037b5ef7bd0222f12111000000000057bdef7bd4212f14111000000000067bdef7bd6212f141114000000000073bdef7bd6212f35000000000014e739ce530000000000037b1ef5bd4222f1111112000000000077bcef7bd6212f21000000000057fefbffd7014f112000000000077dffeffd7011f000000000077bdee6bd62000000000056f7bdef53022f0000000000056b5ad6950000000000017bdef7bd4222f000000000003f0baefd5111f212000000000037bffdffcb012f2000000000037ffbffddb012f32000000000037dffbff5b011f00000000002318c621882000000000016f7bdef5b023f21112000000000037bdef7bda013f0000000000235ad6b5890000000000016b5ad6b1a123f00000000000318c6318820000000000046318c6110000000000012d6b5ad49133f0000000000373fbbeb99016f0000000000018c6318c420000000000077bdef79c023f1111000000000007ffcdffd9015f1111111111000000000007bdef7bce313f000000000007df73fbce015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s5c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 15 32 0x20000000001e75bdef79d10000000001735ef7bdcf023f11110000000000b52d6b5ad600000000001e77bdef39d123f0000000001e77bdef69d10000000001b56f7bded7023f0000000000110c6318c420000000000077bdef79d023f00000000017756efeadd015f2340000000001f5bff7fedf111f11340000000001f7bff7bedf111f211114000000000017bdef7bdc113f000000000175bfeeb7dd015f2221111140000000000f59def7bde313f1112120000000001f6dbf7ff9f012f11110000000000f79def7bce3000000000073def7bdcf023f41000000000135dd66bb8c015f22212220000000001b5ef7bded7013f33000000000077f7ffbfd0112f1114211000000000175f5efbe9d015f11120000000001f5fdffbf9f015f0000000001f7feffffdf015f111141120000000001f7ff3ffddf012f220000000001f6ff77ff9f012f11114310000000001f5ff6fff5f012f11110000000001f3f76fdf9f014f1311111000000000035ef7bded7113f31000000000007fb7fdfde012f0000000001857930af06015f122220000000001f7efdfbf5e014f220000000001f5ffefff5f012f2133130000000000f4fbf7efdf114f320000000001f7bff7bedf111f120000000001b4fff79fde015f20000000001d7fffbffdf015f220000000001f7bffdffcf012f111211220000000001f7bffd7fcf012f3130000000001d7fbff77cf111f20000000000e3bfdd77db015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s5c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 32 38 0x11111220000000001d6fff7ff9c012f10000000000c739ce731c30000000001d6f7bdef58123f1111100000000005294a529481000000000095ad6b5ac4323f000000000117fb63ff4c015f000000000163def7bdce00000000000e3bdef7bde323f111211120000000000e7bdef7bde013f110000000001e3ddfd7b9e015f2222110000000001f3ffff7ddf114f2000000000173def7bdcf013f210000000001b5af7bded710000000000f5bdef7bde323f11110000000001b5ef7bd6d710000000001e57bdef79d023f10000000001b1bff637de015f1000000000014a5294a501000000000172def7bdc0023f1000000000152d6b5ad4800000000000d6bdef7bdc323f1114110000000000f6adef7bde30000000001b4ef7bded7023f321112000000000172f7efcf9f014f111111120000000001f6fff7ff9f012f1220000000001f6bffdffcf012f1000000000194e7394e5310000000000729ce739ce30000000000b4ad6b5ad6033f111111111200000000005294a5214a30000000001c6739ce719023f110000000000f6bdef7ade30000000001b4ef7bded7023f0000000000a4294a521430000000001d6f7bdef5b023f111111111100000000003657fedfc3211f11150 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s5c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,5),(2,35)] 0 38 71 0x11120000000000f7ffbffdc0012f11440000000000f57d9faf80015f0000000001046318c61000000000000339ce739c0323f1111122000000000177e7dfbf50314f111111110000000001425294a5000000000000077bdef7b50323f00000000013353a76a50015f111110000000000b7bdef7bc0013f10000000000339ce739c800000000001b1ef7bded0123f100000000002218c6318820000000001b4ef7bded0123f1111111111111110000000001214a52948000000000000b7bdef79d8323f111000000000006318c63103000000000035ef7bded0123f00000000003089071100015f = true := by
  decide +kernel

theorem seed5 : checkOwnerSeed 36 5 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s5c1).app ((Cheap.HC.of s5c2).app ((Cheap.HC.of s5c3).app (Cheap.HC.of s5c4))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,5),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s6c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 0 22 0x220000000002f7ffdfffbb015f11111333130000000002f5fbf7eb9f114f13000000000037bff7febb111f20000000002b7dfd7fbba015f20000000001f7fffbffbf010f0000000000210840108410000000003d6f7bdef3b023f0000000001c6539ce7391000000000331ce729ca7022f20000000003f7dffeffb7012f1211000000000377affd7fbf211f113130000000001f7efff7bbb112f311000000000177effd7f9f211f33000000000007fbff7fae111f0000000002f7bdef7b9e013f210000000003f5fdffbfbf015f0000000001425294852910000000003b5ef7bdeb7023f220000000002d7b6fda7ad0000000000337f1ffcfbe122f12230000000000377fffefbb114f0000000001425294a52910000000002d6b5ad6b1a023f0000000002118c63108430000000001c6739ce738023f40000000002729ce7318e30000000001c6739ce739023f11111110000000000c6318c431810000000003b5ef7bd6b7023f00000000025294a5210a30000000001214a5290a510000000000e739ce739c233f0000000002318c63108600000000001e77bdef6bd123f10000000003c693f8d23f015f11111110000000000739ce7398e00000000000e77bdef3ad223f20000000002f7cd5ff9ab015f0000000000425294a52010000000002f7bdef7980323f1000000000371def7bdaf10000000003b5ef7bdcb7023f11111220000000003f7bffdfdaf012f10000000001425294a42910000000003b5ef7bdcb7023f000000000373def7bd2f10000000003d6f7bded3b023f0000000000046318c4312000000000033def7bdab123f0000000002e5e1ddbc3b015f00000000006318c6308c10000000003b5ef7bdeb7023f0000000002d6f7bdef2010000000002f7bdef7b00023f000000000373def7bd200000000000356f7bdef30123f140000000001e67bdef73d20000000003d6f7bdef3b023f11111111110000000000277bdef7392000000000016f7bdef3b023f2000000000264e3cd9c39015f1000000000131ce739c8700000000000f79def7b9e323f11110000000001635ad6b18d20000000000f7bdef7b9e323f10000000000f7bdef7b1e10000000001d6f7bdef1b023f0000000001e7d2fdfa1f015f10000000000735ef7bdaf10000000000e77bdef7ad023f1111110000000000139ce7398c10000000000077bdef7ad023f0000000000773d6fe7ad015f000000000014a5294a1200000000000657bdef7b5222f1122000000000073ffdffeb7011f1122112000000000067dfbf7eb5013f1211140000000000677bdef7b5212f000000000031ce739ca700000000000677bdef5b5222f0000000000108421080200000000000677bdef735222f000000000075ebcd7537111f4131111100000000001677bdef3b113f000000000014e539ce331000000000037bdef7b9a023f111110000000000337d5f6fab015f22000000000016fff7ffbd112f313000000000007dfefefbe016f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s6c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 22 39 0x40000000001005294a52820000000003b5ef7bdeb0123f11110000000001025294852820000000003b5ef7bdeb0023f0000000002b4ffd79fb8015f0000000001c37bdef7bc2000000000353def7bdac023f11111110000000003d1f9fb3f3c015f22111320000000001425294a52810000000001a56b5ad6b4023f0000000003735ef7bdaf10000000001e37bdef7bd023f11111000000000331ce739c2710000000003d2f7bdef3b023f0000000003f35bff6b3f015f31100000000006118c631800000000000235eb7b5eb0122f2000000000325a77b969210000000001e57bdef7bc222f000000000350d6b5ad2b00000000001e17bdef7bd222f1120000000003f5fddfffbf214f1220000000003f5bffdffaf011f12110000000003f17fff6fbf014f10000000003f5fdfff7bf214f43110000000001b5ec78dcb610000000001a57bded5bd222f430000000001e57b5ef73d20000000003b56f7bda37122f2420000000001b0ef4bdc1710000000001e56bdef795222f131111440000000000657bdaf7b5212f3000000000361ebcc7515111f1211110000000001d6f7bdef1b10000000000f6bdef7b9e023f00000000006218c631842000000000056f7bdef33123f1000000000176feafdf95015f21111112120000000003f75fbeffb7012f110000000001e77bdef73d10000000003d677bdef3b023f110000000000352d6b5a9630000000000677bdef7b5123f0000000001f5783eaf07015f0000000001421294a52910000000002b5ad6b5a96023f0000000003f7dfffffbf010f4120000000003f5efffbdbf015f3130000000001f3f7efdf80113f23110000000001e3f7efdfbe113f311120000000003f7f7fff6bf114f30000000001e773def7bd113f2000000000331ca739ca700000000001e57bdef7bd222f110000000002318863180630000000001e77bdef73d222f2000000000375fbefdf3e012f220000000003b7fdffefbf012f1220000000003e7ff7ffbbf012f222220000000003e7dfbf7ebd014f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s6c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,6),(2,35)] 0 39 71 0x40000000001c77bdef78020000000001d6f7bdef00023f111111000000000156fdabdf80015f10000000000405294a52020000000002f5bdef7b80123f1111000000000231ce739ca000000000002f7bdef5b80123f000000000274ffcf9fa0015f11000000000333def7bda01000000000335ef7bdeb0023f114110000000001256b5ad6b000000000003735ef7bda0123f1111111121000000000376fff77fb0012f111411000000000146739ce7300000000000373def7ada0123f000000000277bdef739030000000001677bdef7b0023f111000000000000250004a0015f = true := by
  decide +kernel

theorem seed6 : checkOwnerSeed 36 6 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s6c1).app ((Cheap.HC.of s6c2).app (Cheap.HC.of s6c3)))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,6),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s7c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,7),(2,35)] 0 0 8 0x40000000001c77bdef73c10000000003d6f7bdef38023f111151112140000000000f7bdef7b1e013f000000000010c6318c2300000000000277bdef739123f0000000002d7fcdbff1b015f0000000000d7bdef7b5c10000000001d6f7bdef58023f000000000090a5294a521000000000173def7bd4f023f111221220000000001e7dfbf7e5d014f111113000000000077bdef7b56313f0000000001d3febb7f57015f0000000000b5ef7bde6000000000000b7bdef7b48323f000000000021ce739c6610000000000e77bdef72c023f10000000000c6318c6308300000000005256b5ad6b10000000000635ad6b52d033f11220000000000f6fff7ff2f012f1111000000000052d6b5ad631000000000077bdef7b46323f10000000000a57f34af66015f111000000000040108421002000000000035ef7bde77123f000000000052d6b5ad630000000000076bdef7b56323f111111111122000000000076fff7ff37012f1212000000000037f7feff57011f1112000000000077ffbfdd77312f1000000000010c63188631000000000077bdef7b56023f111111411000000000005ffbff776011f00000000002082041040215f000000000002739ce7391000000000033def7bd6b023f111141000000000031fddf3f3b015f111114000000000016f7bdef79013f11411111222000000000016fff7ff3d012f11110000000000108421004020000000000077bdef73d123f11110000000000014a5294211000000000016b5ad6b58323f100000000001402c68058015f111211000000000007fae7ff5c015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s7c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,7),(2,35)] 0 8 19 0x1131111111131000000000394e739ce00013f2220000000007e7ff7dfb7f012f20000000003e7ff7dff6f015f223330000000007b777feff5f111f1220000000003f7fffeff3f114f20000000005e77bdef73d013f44211133113000000000776fdfb776f014f33313000000000076fdfb776f014f33000000000077efff7f73112f0000000001f3bf3f7767015f22120000000003f7efdfbf7e014f441122311320000000007b5ef7bde77113f111220000000007f6fff7df3f012f111220000000001a6eb35dd66015f21000000000352d6b5ad6b00000000006f7bdef695e323f0000000007f76fffed7f015f11111111111130000000005a56b5ad600013f10000000005a77bdef73810000000007b5ef7bd670023f140000000005e57bdef73d10000000007b5ef7bd677023f0000000006729ce7314e30000000003d6f7bde77b023f1111220000000007f6fff7f73f012f111000000000731ce73946700000000005e77bdeb73d123f1222000000000504bba09774015f140000000001c6739ce33900000000006f6bdef7b5e323f111111110000000006f7bdef795e1000000000773def7b96f023f1000000000010c63188632000000000077bdef7b56123f0000000005d64ebbc957015f111213000000000773def7bd60113f000000000771def7bd6f10000000007b5ef7bdc77023f11111000000000775ebefbd7d015f14111110000000001c6739ce63900000000003b5ef7bde37123f10000000003e7f57cfe2f015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s7c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,7),(2,35)] 0 19 34 0x2000000000350d6b5ad6b00000000007b1ef7bde77123f110000000006719ce7394e00000000007b5ef7b5e77123f13111120000000001004210842120000000006b5ad6b5a56323f000000000050d6b5ad6b00000000000f5bdef7b4e323f0000000003f1f77f3e6f015f1120000000007f6f7f7ff3f112f1110000000007f6d7ffda7f015f2220000000005a77bdef73810000000007b56f7bde70023f2231111110000000005e37bdef73d113f410000000005e773def73d10000000003d677bdef7b023f111111110000000006731ce7394e00000000005e77bde773d123f110000000005e77bdee73d10000000003d677bdef7b023f10000000002d635ad6b1a30000000001e77bdef73d023f00000000005256b5ad6b00000000000e77bdef72d123f0000000000100421084200000000000677bdef735123f0000000000310c631842300000000001677bdef7b023f100000000009071120e22015f20000000000739ef7bd6f00000000000f7bdef7b4e122f0000000007f7bffdff6f012f21220000000007e7df7ffb7f012f2110000000003f7dd7ffb2f015f231140000000003f5efdfbf7e113f22130000000006f7cf7bdf7f211f1231120000000003f7efdfbe7e113f20000000007b5ef7bde77013f0000000003d6b7bdef7b10000000006f7b5ef7b5e023f4133311330000000003d6f7bde77b113f210000000007f7b5fef63f015f220000000007f77bffff7f114f220000000007f3fbdffe7f012f220000000003f7fbffff3f114f20000000005e77bdef73d013f0000000001c6719ce73900000000002f7bdef7b1e123f0000000007f7fdffff3f015f20000000007f7feffff5f015f3330000000007e77f7def7e014f3130000000007f2ff7fef7d111f2220000000007f3ff77ef7d111f2331000000000377ef7dff3f011f0000000007e6ff77fb3f012f1220000000007f3ffdffe7f012f20000000007f5ffefff7f012f41313000000000577bff7fe70111f11130000000007f3ffd7fe7f012f110000000005e77bd6f73d00000000007735ef7bd6f123f111111111411333130000000006f5fbf7e75f114f1331330000000007e7dfb77e7d014f33000000000076fff7ff37112f31000000000037eff77f7b012f1200000000041013830270015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s7c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,7),(2,35)] 0 34 38 0x110000000006118c63184400000000003d4f7bdef78123f1111111220000000007d6fff7ff3c012f1110000000001846318c23010000000006d7bdef7b5c023f100000000025294a5284810000000005856b5ad6340000000000695ad6b5a54333f1111000000000057ffbffd74312f00000000059544b3a814015f11111141000000000300c6318c6220000000005e77bdef63c123f10000000003e5d77dba6e015f000000000390e739ce0000000000002739ce73900123f2110000000001806318c6300000000000733def7bd68123f1111110000000004a1094a52143000000000773def7bd6f023f11111220000000007e3ff7ffb7f012f111220000000007f2fff7ff3f012f1000000000352d6b5ad6b00000000006f3bded7b5e323f10000000001425294252910000000006f3bdef7b5e023f111511111540000000006f3bdef735e313f111111000000000073bdef7b563000000000073def7bd67123f11150 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s7c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,7),(2,35)] 0 38 71 0x111150000000002f7bdef7b00013f0000000001214a5294000000000000356f7bdef00123f11111000000000277fe4eff00015f0000000005a77bdef70010000000005b5ef7bde40023f111110000000005b77bb7ef40015f40000000004a56b5ad62000000000006e7bdef7b40123f4111120000000006f7e7ffbf60112f11111110000000006f7bdef6b4010000000002d6f7bdef60023f0000000002d6b5ad634010000000004e77bdef720023f10000000002d6b5ad6a4010000000006b5ef7bde60023f10000000004e2259d4420015f000000000673def7bd601000000000677bdef7b40023f000000000421294a52103000000000773def7bd60023f112000000000777fbffdf70012f1112112000000000767dfbf7e70014f000000000677bdef5b503000000000735ef7bde70023f000000000773def7ad601000000000356f7bdef70023f10000000006727acf4f50015f411121000000000296b5ad6b5800000000007b5ef7bce70123f11111130000000001a56b5ad61010000000000b5ad6b5a50023f0000000007377ee6ef58015f = true := by
  decide +kernel

theorem seed7 : checkOwnerSeed 36 7 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s7c1).app ((Cheap.HC.of s7c2).app ((Cheap.HC.of s7c3).app ((Cheap.HC.of s7c4).app (Cheap.HC.of s7c5)))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,7),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s8c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 0 19 0x55150000000007d77efbf600112f2212220000000001846318c63110000000006b5ad6b5ad6023f0000000006318c6118c61000000000bd6f7bdee7b023f2220000000001d28e9474a31000000000be75f7afad7022f222000000000df7efff7efb012f000000000bd6f7bdae000000000000b73def7bc80123f11211112000000000b55ff6bbeed015f511110000000007b5ef7bde00113f2110000000007f6feffdedf015f0000000005a56b5ac6b40000000000bc6f7bdee7a123f1211000000000d635ad6a4ad0000000000bd6f7bdae7b123f000000000fe577fdaeff015f1000000000b52d6b5a40000000000009e7799ef680122f0000000005b4ef6bd6402000000000de77bdef680122f000000000ad6b5ad62400000000000ce77bdef6a0122f000000000735ef7bd6f02000000000d677bdef6b0122f0000000009c73bdcf69c1000000000794ef7bd674222f0000000006b5ad6b52d60000000000de73bdef6bd122f122113000000000df3f7efd6bf013f0000000007b5ed7bd6f72000000000ef7bdef72de022f10000000007b5a773d6d32000000000de77bd6f6bd122f0000000007b5ef7bc6f72000000000bd6f7bde67b022f000000000857a5e7e6ff111f32000000000394e739ca732000000000ef5bdef7ade123f332000000000e75fff7f2ef016f000000000394e739cc000000000000773def7bc00123f112000000000631846318c62000000000bd6f7bdec7b023f111000000000173def7bccf10000000000f7bdef78de023f20000000006d7e6dbfcdb015f13131110000000002d6f7bdee60113f1111111000000000356f7bdee70113f113111130000000003c6f7bdee7a113f0000000003d4f7bdee7b10000000007b5ef7bde77023f22111130000000003d6f7bdee7b013f100000000025294a5284a10000000007b5e77bde77223f111220000000007f7bffdfe6f012f112121111111123000000000394e739ce73013f0000000003d6f7bdec7b1000000000773def7bc6f023f12000000000664e3cd9c79015f0000000000e739ce329c1000000000373def7bcaf023f0000000001842edd0c211000000000373fbbfba9f026f0000000000e3bcef72de10000000001b1ef7bded7222f0000000000e7bcef62de10000000001d6f7bdee5b022f0000000000f3b9ef70dc10000000001b5ef7bd6d7222f0000000000635ad6b48d00000000000b5ef7bdac7222f000000000003b9ef78dc1000000000005ef7bded6222f000000000091d23a464800000000001f3bfc5e4ce121f10000000000d6b5ad6a4a0000000000072def7bcef123f111111110000000000b6df57daea015f000000000035a56b5ad62000000000056f7bdee73023f000000000077f7fffef7115f000000000016f7bdee7b0000000000035ef7bdef3123f233000000000003ffdffefe112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s8c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 19 37 0x323000000000fe7fffbfe3e016f2000000000de33bdef69c0000000000f63def7bcee123f211122000000000f73def7bcef113f12111221000000000f73def73cef113f000000000011ef7bdef52000000000013def7bced123f0000000007e3dfbf7efd114f0000000008c4318c621800000000007b4ef7bdef7122f22000000000fb5fff7fefe014f0000000000e539ce729c00000000003b5ef7bdeb7122f0000000001d08e9474a31000000000fa47d63ea1f022f53000000000df6fff7fe80112f24000000000ff6feffdefb011f0000000007b4ef3bdef72000000000bd6f7bdee7b023f2000000000ff2ffdffeff012f000000000bd6f7b9ee7b10000000007b4ef7bdef7023f000000000bd6f7bcee7b1000000000de67bdef6bd023f3331321000000000bd6f7bdee7b013f2000000000df6fe9aeef7016f13000000000ef777ffbee0012f2110000000007314e739ce70000000000de57bdef6bd123f112000000000ff37fdffeff012f111111113000000000e607dcd0eb9015f2212000000000394a739c6732000000000e739ce730ce122f20000000007d7befdf6ef012f2233110000000007a7dfbf7ef8113f2331140000000007e5dfbf7efd113f1231000000000ff7d7f7feff214f11331120000000007e7dfbf5efd113f2230000000001004210842110000000006318c6318c6023f22231230000000007b5ef7bdef7013f211110000000006b5a56b5ad60000000000bd6f5bdee7b123f111000000000c6310c6308c0000000000bd6f7bde67b123f000000000e7394e738ce0000000000bd6f7bdec7b123f100000000001294a5284a1000000000035e77bdef3223f1000000000e67a5cdf4b9015f22211222000000000de77bdef6bd013f22000000000fb7fdffeeff012f122000000000fe7ff7ffaff012f1120000000007f7ffeffeff010f113000000000f77fbf7def0012f2131000000000df6bff7feff111f1111111000000000ff7ffb7fcff012f222000000000d26e7a5dcf4015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s8c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,8),(2,35)] 0 37 71 0x4739ce7380030000000004a5294a520010000000005635ad6b400033f00000000046318c630000000000000735ef7bde00123f111110000000007b5ef7bde00013f111220000000005f7efff7e00012f11111210000000005f7bff7fe00011f11211112000000000773def7bc00013f1000000000505e4a1bc00015f2000000000ad6b5ad6a0000000000002b5ef7bde80222f212120000000008d7b5f7fe80111f000000000ce539ce728010000000005b5ef7bdec0023f10000000009c67398e60010000000005b5ef7bdec0023f2000000000094a5294a0020000000001e77bdef680023f000000000df5ffebee80016f000000000a52d6b5ac600000000000ed7bdef7ac0123f23000000000ed7fffff6a0016f2222000000000f76fdfbf6e0014f000000000f73def3bce01000000000735ef7bdef0023f20000000001046318c63000000000002739ce73880123f000000000e53d122f29010000000007776cdbbab0026f1000000000886318c62180000000000795ef7bdef0223f11111211111000000000b976573eca8015f000000000295ad6b5a8020000000009c6739ce600023f000000000695ad6b5ad40000000000bd4f7bdee78123f0000000007114e739ce420000000001846318c6301000000000d435ad6b4ac033f111511111140000000001846318c6301000000000711ce738ce4223f000000000095ad6b5ac42000000000053def7bcec023f000000000bd57f7baeec015f = true := by
  decide +kernel

theorem seed8 : checkOwnerSeed 36 8 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s8c1).app ((Cheap.HC.of s8c2).app (Cheap.HC.of s8c3)))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,8),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s9c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,9),(2,35)] 0 0 12 0x410000000018d6b5ad61403000000001de77bdef580023f11000000000e739ce731ce0000000001de37bdef5bd123f20000000018c6118c61181000000000f73def7b5ef023f11122000000001fe7ff7ff1ff012f110000000015a56b5ad4b50000000001ef7bdeb71de323f000000001de77bde75bd1000000001ef7bdef71de023f1120000000000e77bdef5ad1000000000073def7b5ef023f220000000008d3851b70a3015f1121113330000000006310c6318c63000000001ce739ce719c123f1000000001ef79def79de3000000000f73def7b9ef023f14000000001394e739c8730000000001ce739ce619c123f12000000001dd71fbbe1f7015f000000000c6318c630800000000000735ef7bdcf0123f11000000000ef7adef78de30000000007b5ef7bdcf7123f0000000007b5e77bdcf71000000000bd6f7bdec7b023f11000000000d635ad6b4ad00000000007b5ef7bd4f7123f3000000000f76a7efd4fd015f10000000004635ad6b52020000000002d6f7bded60123f0000000006539ce7394c20000000003d6f7bded78123f41111111110000000000635ad6b52d20000000000d6f7bded6b123f10000000002c7b959f52b015f11120000000003f6ef7fddaf015f10000000001846318c4310000000000373def6bdaf223f0000000003f7ff6efdbf016f1111111111114000000000077bdef79d6313f0000000001f3fe3e7dc7015f0000000000a56b5ad4a500000000000731ce739ce122f21111000000000031ce739cc720000000000b5ad6b58c600000000000739ce739ce132f41111000000000073def7bde7112f0000000000f71ff8fdc7012f000000000033def7bde02000000000035ef7bdcf0022f5411141140000000000534ef7ade7212f0000000000739ef5bde72000000000077bdef79d6022f41214000000000073def7bde7012f1110000000000370feefdf7111f0000000000214a5294a11000000000016f7bded7b023f1121000000000013ff7fedfd011f11000000000013def7bdad20000000000077bdef5bd023f1000000000017dd6ff9ad015f34110000000000075fcffdfe211f14000000000007feffddfa011f51110000000000077ef7edde014f14110000000000077fefddee211f000000000003def7bdee113f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s9c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,9),(2,35)] 0 12 32 0x242241111114000000001de77bdee5bd1000000001bd677bded7b023f000000001ef73def71de3000000001de77bdef5bd123f110000000000314e739ce720000000000677bdef5b5123f0000000011d52e3ba5c7015f2000000001bd6b7bded780000000001ed7bdef79dc123f000000001de73bdef5bd0000000001ef73def79de123f1112111134000000000077bdef79d6113f000000001dd73fbbe5f7015f241121000000001ee7dfddf9fb015f1000000000bd4f79dec001000000000f73d6f7bc00222f000000000d53d6f6bdec2000000001bd6e3bded70122f0000000013c2f7b9e57b1000000000f73d6f7bdef222f2000000001bd6e3bded711000000001de773def5bd022f22000000001fd7f6fff5ff011f22000000001fe7f77ff9ff011f000000000d6352d6b5ad0000000001bd6f7bced7b122f000000001bd6e3bd6d711000000000f73d6f73def222f50000000016b5a56b58d60000000000f33d6f79def222f000000001bd4f79de47b1000000000f73d6f7b5ef222f0000000003d6773ded3b1000000000773d6f7bd6f222f3000000000e91d23a4548000000000095332461567121f2000000001ff7fbfffdf7010f122000000001fd7fefff5ff012f333000000001fe7ff7fe9ff111f3000000001ff3ff7fedfd011f122000000001ff3ffdffcff012f21153000000001bf77fefbdff111f31000000001fe7ff6ff9ff012f2000000001f75dfefb9fd015f111000000001bd6f7b5ed780000000000f53def7bdec123f1000000000631846318c61000000001bd6f7b5ed7b023f11111000000000f73def7b9ef1000000001ef7bde779de023f5000000000bf7fff7fcff110f4222000000000e97d1d2f83a015f2313000000001eb7dffbfd78111f2122000000001fe7ff7bf9ff012f332000000000ff77ffbdddf112f220000000017b5ef7bdcf7013f2120000000017f7bffdfdef012f222000000001bf7dffefdf7012f51113000000000ef7bdef7800112f511150000000016f7bdef7900112f10000000015a56b5a54b50000000001ef7b9ef79de122f1000000000740e91d21a400000000000b70bae7ddf121f20000000014a5294a10943000000000b50d6b5ad6b122f2122000000001ef5f7efbd7d012f000000001ce739ce518000000000016b5ef7bdce0123f000000001735ef7bdcf01000000000f73def79de0023f11212000000001ff3fedfdcff012f1122000000001e74ffcf9df9015f20000000018c6310c61183000000001394e739cc7310000000016b5ad6b48d6033f1000000001df7ff3fedff016f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s9c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,9),(2,35)] 0 32 39 0x1795ef7bdcf01000000001b96f7bded78023f1112110000000011846318c4300000000001eb7bdef71d8323f1000000001f969ff3d1f8015f4000000000c4318c6318c0000000001bc6f7bded78123f1111000000000a5294a429481000000001dc77bdef5bc023f111000000000017feffddf8311f000000001ec6ffd8ddf8015f130000000017e7ff7ff900112f3311133000000001004210840103000000000d635ad6b5a0123f0000000017a5ef7bdcf00000000001da77bdef5b8123f000000000200842108400000000001dc77bdef5bc123f1000000000200842108420000000001de773def5bc123f23224000000000fc7bf7efdfa014f2112000000001fe3ff5ff8fe012f000000001384e739cc720000000001de77bdcf5bc123f1000000001de77bdeb5bc1000000000f63def7bdee023f000000000d635ad6b1ac1000000001ee7bdef79de023f000000000721ce739ce60000000000de77bdef4bc123f2000000000363def7bdae20000000001e77bdef5bc023f00000000000739ce719c1000000000003def7bdec223f000000001707b75cb83c016f2000000001ad2b5ad695a3000000000f72def7bdef123f1000000000f73def73def1000000001ef3bdef79de023f0000000017b1ef7bdcf70000000000f73def79def123f1000000001bf2ff7f5def015f2000000001735ef7bdcf01000000000f71def7bde0023f4111000000001fe5ffdefdee115f1114112000000001ff5ffdcfdef115f110000000000b5ef7bdce71000000000071def7bdef023f1000000001b45ef68bded015f33311111000000001bc6f7bded7a113f111111000000001fe6bbfdd57f015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s9c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,9),(2,35)] 0 39 71 0x41141000000000ef3fddf7c00015f1000000000352d6b5ad000000000001677bdef7900323f111110000000017f7ffbffd00012f111211150000000016f7bdef7900313f10000000014e739ce51003000000000310c6318c0010000000015a56b5ad400033f000000000500cca019000000000001160a32c1400225f40000000002318c6318800000000001ad6f7bded00123f400000000084318c631802000000001bd6f7bded00023f414111100000000006318c6310020000000003d6f7bded00023f000000000a57e94bfd00015f44000000001de37bdef5801000000000d73def7bdc0023f11111140000000005f3f4bf7c80015f111550000000016f7bdef7900313f4111122000000001ef3ffdffce0012f10000000002d6f7bded6000000000006f7bdef7940123f10000000012f77a5fed40015f20000000001425294a5001000000001677bdef7900323f441111111111111111111000000001e77bde779d03000000000f73def7bde0023f111000000000942529425201000000001e77bdef79d0023f1110000000011046318c4300000000000f73def7b5e0123f11411150 = true := by
  decide +kernel

theorem seed9 : checkOwnerSeed 36 9 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s9c1).app ((Cheap.HC.of s9c2).app ((Cheap.HC.of s9c3).app (Cheap.HC.of s9c4))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,9),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s10c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 0 14 0x23000000002942529481280000000003795ef7bdaf4123f000000002731ce6398e71000000001ef7bdef5bde023f13323000000003b97ffe9d8bf016f15000000003bf7dffeeb80012f0000000038c6739ce3201000000001ef7bdef6bc0023f12000000001ef7b5ef6bde3000000003bd6f7bdeb7b123f2000000003fe7ff7febff012f22000000003ff3ffdfeaff012f000000003bd6f7bdcb7b10000000037b5ef7bcaf7023f123000000003af6775fcaeb015f1000000002310c631800000000000016f7bdef7300323f10000000006318c6310c00000000003ce77bdef3a0123f000000001a56b5ad63502000000002f73def7b1e0023f000000000e639ce731ce2000000003de77bdef3bc123f000000003de37bdef3bd1000000002f73def7b1ef023f41111111111111000000002b52d6b5a16b0000000001ef7bdef63de323f1000000000de77bdef2bd1000000000ef7bdef72de323f12233000000002261044d2089015f333000000001bf77feff9ff011f11114000000000ef7bdef7ac0013f000000000394e739ca701000000000cc739ce729c2000000000ad6b5ad6a58033f0000000007b56f7bdaf71000000000ef73def7ade323f211000000000bd6f7bdea7b0000000000ef7bdef6ade323f3000000000ed777dbeafb015f000000000116d33ccb601000000000677bdef7b50222f0000000005e77bdef33c00000000006e7bdef7b5e222f0000000003d2f7bdeb7b1000000000773def7b96f022f0000000006f2bdef795e20000000003d6f7bdeb7b122f11240000000007f7befef35f014f0000000003d6d7bdeb7b10000000006f79def7b5e222f220000000007f3ffdffa7f011f1000000000037bdef7b5a2000000000016f7bdeb7b122f0000000007629fdbfb7b111f00000000025294a5290000000000001677bdef3b0122f13000000000377effdfbbf011f220000000001e7ff7ffbdf112f11000000000076ffdffbe0211f140000000000f3ffdffaef012f212410000000000e7ff7fbbef212f10000000000f7ffbff9ef012f0000000000318c6318c61000000000052d6b5a96b023f22110000000000747fddfbf7210f000000000075fffffbf7110f331333000000000037bdef7bda113f41000000000014ffdffbfd210f000000000015fffffbfd110f231000000000006c87643b21000000000007737b9bdc022f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s10c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 14 34 0x2000000002310c63188600000000001ed5bdef7bdc222f124000000003ff5feffdbfb011f10000000037b5ef7adaf71000000003de57bdef3bd022f0000000039c4739ce3390000000001ef5bdef73de222f23000000003bd5deeef377012f000000002644993260c90000000001fb67efdfbf7124f2000000000a5214a5294a2000000003de37bdef3bd123f000000001f347cf9f3e71000000003bf56f9fbb7e324f000000000a5210a5294a2000000003de77bdef3bd023f000000000a5214a5214a20000000035a56b5ad2b5123f0000000000731ce739ce00000000001e77bdef39d123f0000000000d635ad6b4a20000000000735ef7b9ef023f0000000006303b7431851000000003ee14bbff34a026f132000000003ff7affffbbd016f223000000002f73cef7b9ef10000000037b5cf7bdaf7022f12000000002f73def739ef1000000001ef79def7bde022f3330000000039f3cfde7af3012f000000002d634ad6b1ad00000000037b1ef7bdaf7123f0000000018c6218c631830000000037b56f7bdaf7123f000000002731ca7398e71000000003de76bdef3bd023f0000000016b5ac6b5ad62000000002f73cef7b9ef023f0000000001b5ef7bdad710000000000f7adef7bde223f000000000016e7bdeb7b0000000000035ef7bdaf3123f000000003ff36afffbdb016f221133000000003ed7f7ffbbfc112f4111000000000e7394e739ce0000000003bd6f7b5eb7b123f1110000000001a5635ad2b500000000003d6f7bdeb3b123f000000000021425290a50000000000077b5ef7bd6223f11000000002d1775a3eab4015f223000000003f77fbffdbfe012f2221322000000001ef7bdef7bde013f22120000000037d7fefbfbdf015f3333000000001ff3ff7febfd011f2000000003ff7ffbff9ff012f132222220000000008421084210810000000016b5ad6b5ad6023f3111135000000001eb7bde75800212f1000000002731ce7398000000000000ef7bd677a00222f33311133000000001677bde73b00212f0000000039c67394e3000000000001cf7bde77bc0222f335411353000000001e75bde77ad0212f1333000000002f701ef7b80f1000000001ef69de77bce222f000000002d635ad6b1ad0000000001ef78de77bd6222f0000000035a56b52d2b50000000001ef7bd677bde222f122000000003ff3ffd7faff011f000000001ef7bde73bde2000000002f73def7b9ef022f0000000001c67394e3390000000000373def7b9af122f3000000000576df17bbbe111f0000000035a56b5ad2b50000000001ef7bdeb7bde123f1212000000003ee7ffddfbfb015f22212222000000001084210842101000000002d635ad6b1ad023f0000000023c78f1e38780000000001fb77efd7bf7124f221000000003ff1ffffbbff114f000000003ff7dfffbbff214f12313000000001fe7fdffb9f7111f310000000000f6ffdfbbef211f000000002f73def7b9ef013f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s10c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,10),(2,35)] 0 34 71 0x12112000000000ff37fdbf800012f122000000001bf7dffef800012f111112000000001ef7bdee7800213f000000001ff61bfef800016f000000000b52d36a5a0020000000026b7fcd7fa00025f1000000002352d6b5a90000000000012b5ad6b5a00223f000000002773def7b9000000000001677bdef7b00323f111111110000000016f7bdeb7b0030000000037b5ef7bda00023f111511110000000006f7bdef7a00313f000000001352d36a5a00215f0000000021214a52900000000000012f7bdef7b00323f122000000003af7f7ffbb80012f11451111000000000af7bdef7a80313f0000000033f7b67ff280015f000000002110c631880000000000035e77bdef300123f11122000000003dd7fefff3c0012f1410000000035f5d6bfbac0015f4451111000000001cf7bdef7bc0113f000000002a52d6b5a9600000000001e77bdef7bc0123f1111111111000000002e73def7b9e00000000001ef7bdef3bc0123f111114000000001ef7bdef79c0113f1000000003074ce0e99c0015f0000000035256b5ad2b00000000002f63def7b9e0122f22000000003f77ff6ffbf0114f000000002310c63188600000000001e77bdef5bd0222f0000000007423a51d2801000000003c25e16f0b70022f414120000000037b5ef79daf01000000003b96f7bdeb78023f11000000002fa3fdf57bb8015f313115000000001bd6f7bde800112f5111140000000033d6f7bdeb00112f000000002f53def7b9ec0000000001ed3bdef7bdc222f222111144000000001ad5bded7bdc212f20000000016929d6b49cc3000000003bd6f7bdeb78022f3111314000000001ed73def7bdc212f2122000000003bd7efdfbb7c013f21000000003fc7fb7ffbfc211f22000000003fd3ffdffafc011f22122000000003f56fdfbf3ec013f000000001ed7bded7bdc2000000003bd6f7bdeb78022f1000000000ed7bde76bdc2000000003bd6f7bdeb78022f000000000b06f7bd82781000000000ed79def7acc222f30000000017d06bd8eaec111f0000000006218c6318c610000000039c6739ce338023f223131131000000002f53def7b9ec112f000000001290a1294a523000000002d635ad6b1ad022f1000000000e739ce719ce10000000037b1ef7bdaf7022f53111132000000002f73def7b1ef112f41114000000000000a5294a5230000000000039ce739ce022f000000001902c87643b210000000027513ac9d24e022f = true := by
  decide +kernel

theorem seed10 : checkOwnerSeed 36 10 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s10c1).app ((Cheap.HC.of s10c2).app (Cheap.HC.of s10c3)))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,10),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R2.H1 := by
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
