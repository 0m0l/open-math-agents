import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R2

-- Step oeis-a325480.R1.H3.R2.H3.R1.H1.R2.H3: hypothesis H3 of reduction oeis-a325480.R1.H3.R2.H3.R1.H1.R2
-- Credit: @edjez
-- H3 := ∀ i < 25, 18 ≤ i → A325480Modular.checkOwnerSeed 36 i = true
-- The certificate checkers and their soundness proofs (namespaces Cert, Fast, Free, Cheap) are copied
-- from @adammcarter: Cert from the merged proofs/oeis-a325480.R1.H3.R2.H1.lean (PR 225442), and
-- Fast, Free and Cheap from PR 227235 (proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225442
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227235
-- The certificates below were generated for width-36 seeds 18 to 24 (fail-first prime order, class kills).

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
theorem s18c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 0 21 0x1140000001ad635ad6b5ad010000003def73dee3bde0023f110000002739c67388e73900000003bdef7b5eb7bde123f0000001ce731ce239ce720000002f7bd6f7a9ef7b023f133220000003f3d67e7a9fcf5015f5555550000001bdef7bde00000312f0000000c6310c630000000000002bdef7bde20000322f00000016f735ef730000200000033def73de30000322f110000003dfff7bff2c000314f550000003b5cf6bde2700030000001e57b5ef63d000222f0000001cf6b5ee73dee020000003bdef7bde37bc0022f140000002d6d4016b2b40810000001af795ed73def4222f5510000003cc6725e633d2f10000001ef7b56f73def7222f150000001ee7b5cf73def720000003def73def3bdef022f0000002739c67390e73900000001ef7b5ef33def7222f000000016b52d6b1ad6b000000002f7b5ef739ef7222f33333000000057ed71fb3be1b111f555500000015fbf7efd90000314f410000001ef7b4ef79def720000000f7bd6f7b9ef7b123f11000000017bd6f7b9cf7b100000000f7b5ef79def7023f200000016ffe6dff8dbff015f550000000eff77ffeae000114f50000000ff7d7fffaff00214f1300000007cf972e78f9f310000000dfbf7efdabf7e023f2230000000fff77ff6afffd114f3220000000a5294a5284a52100000004a5214a5294a5023f5115500000003def7bdeb0000012f11500000007bef7ffda7800314f00000004c731ce731c00200000003def7bdeb7800122f00000004e731ce731c00000000003cef7bdeb7a00122f000000056b52d6b12d68000000003ded7bdeb7bdc322f000000018c6118c2318c1000000067394e7394e73000000002d6b5ad6b5ad6232f000000056b52d6b12d6b000000003def6bdeb7bde122f300000002d6b5ac6b5ad6200000005ef73def33def022f52211222000000039ce739ca739c000000002d6b5ad6b5ad6222f00000004e731ce731ce7200000003def7bde37bde122f51111333000000005ef7bdeb73de312f244444000000000376fdfb77af213f30000000285542aa1550a0000000010ec07643321d122f00000002e7b5ef7b9e00200000001ef73def3bc00123f2000000035ad6b5a92b40000000001ee73def3bde0123f00000001ad615ad2b5ad100000002f7b5ef7b9ef7223f00000002f7b5cf7b9ef7200000001ef73def3bdef123f00000002108421080210000000001ef73def33def123f33300000003e6f5dffb37ee016f00000000e9d3a74a9d3a000000001bf76fdfbd7ef124f00000000bde77bdae7bc000000000f7a5ef7bcef6223f2000000004f448bca6a24100000000f5a77efbad7b026f1000000007fd7fffbf7ff115f000000000ef7bdeb7a0030000000027b5ef7bda00223f4000000003735ef7bdaf02000000001e77bdeb7bd0123f21110000000039c67398e3390000000001ef7bdea7bde123f410000000003f6fff3fbbf012f241000000000017f7fbbbfd012f000000002d77ddaafbb5015f0000000007b5ef7bdc002000000000f73def3bc00022f23130000000017356f7b9cf72000000000f735e63bdef122f21220000000001c67398e53900000000003b5ee7bdcb7222f000000000ef75ffbb93f111f3110000000001f7bff3fedf111f000000000ff77ffbfedf112f2230000000001f77ffbffdf112f22222 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s18c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 21 33 0x2220000000e7384e739ce72100000037bde67bdaf7bc023f11000000139ce639c8739c30000000e7394e739ce73123f11100000037e7e6fcf9df9f015f2222212111111123333330000003949f7293ae527015f230000001ffff7bffbff7f010f2240000002f7bd6d7b9ef7b00000003def73d6f3bdef123f13330000003e9ff7d3fbfa7f015f1550000002fff77f3fa0000011f00000012f7b1e57b00002000000277bd6f7b90000122f00000018c6318463000000000002b7bd6f7b98000122f00000035ad6352d2800000000001cf7b5e77bc000222f0000001a77b5e57bd00020000002f7bd6f7b9e000122f000000339ce731ca738000000002f7ad6f7b9ef60122f0000002f6b96f7b1eb7810000001ef7b5e77bdef0022f0000001ef795a77bded420000002f7bd6f7b9ef78122f10000001ce731c6739ce700000002f7bd6d7b9ef7b122f0000001ef7b5e73bdef720000002f7bd6f7b9ef7b022f3440000000007f777fbff5f211f3000000217e9797bbfe5f111f33330000003effd7fbfb7fef011f1333300000017fff7f6bbffff016f44420000003bdeb7bd6b7bd830000001ef7b5ef7bdef0023f0000002d6b52d631ad6b00000001ef7b1ef7bdef7123f110000003bdef7bd637bde30000001ef7b5ef73def7223f00000001ce739c6339ce300000006f7b5ef7b5ef7123f22330000000f7bb1ef733dee015f24112220000003ffcd7ff9afff3015f44440000000611846318c40020000003bdef7bdcb7800023f2211133300000037bde77bdaf780113f10000001ce731ce539ce0000000037bd677bdaf7b0123f100000014a5014a5294a420000002f7bd6f799ef78023f1100000037bde75bdaf7bd10000003def73ded3bdef023f10000003bdef7b9cb7bde300000037bde77bdaf7bd023f100000037bde77bcaf7bd10000003bdef7bdcb7bde023f0000000631846310c63120000003bdef7bdc37bde323f112222222000000265c14cb839970015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s18c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 33 47 0x412410000003fb777f6ebf800015f550000001edff7ffb80000312f140000003f9ff7fefbd800011f0000003dc7735ef3bc0000000003bde77bdeb7800123f110000000057b5ef7bd4002000000005ef7bdeb7000123f0000001f9f76fdfbf400114f1110000001ce731ce719c0010000001bcef7bde97a00323f0000003fefc7fdf9fe00015f555550000003d73f7efdbb000314f150000003fb7f5ffebf800012f0000003de773def3bc0000000001ee7b5ef7bde00123f0000001290a5294a520010000002f73d6f7b9ef00023f0000001ef6b5ef7bde0010000003bd6f7bdeb7b00023f22111240000001ef7b5ef7bde00113f111110000001ef7b5ef5bde00100000037b5e77bdaf700023f00000035a5635ad2b50000000001ef7b5ef73de00123f4000000000352d6b1ad0000000000017b5ef7bdc00223f511150000000007b5ef7bde00213f0000001d0093a012740000000002e2225c440b800225f44000000074a3251d28e8010000003abbd5deaaf500022f40000002d6952d6b1ad40000000037bdc77bdaf780123f0000001ad4a5ad6b5ac0200000037bde77bdaf780123f1400000017bde77bd8f78010000001bdcf7bde97bc0323f140000003bfdc77fb8efc0015f44411144140000003e7e77cfcaf9e0015f244200000016b5256b5ad60000000003de773def3bd00122f0000001ef731ef7bdef020000003def73def3bde0122f0000003def71def3bde010000001ef735ef7bdef0022f110000003def739ef3bde010000003bde77bdeb7bd0022f0000001ef735ef5bdef020000003def73ded3bde0122f0000001ad635ad6b5ad000000003def73dee3bde0122f0000002529425290a52010000001ef735ef73def0222f0000000739467398e73000000001ef735ef79def0222f3331000000000177fefbffd0014f300000018044026013000100000027073039c1ce00022f2240000001ef7a5ef7bdef0100000037bda77bdaf7b8023f110000002739867398e73800000001ef7b5e77bdef0123f21100000000b5a56b5ac6b02000000007b96f7b9ef78023f000000000eb7bdeb7ad830000000007b5ef7bdef0023f0000002bbfa577f1aef8015f2221100000016b5856b5ad6b400000002f7bd6f3b9ef78123f113330000003bcfc779f9ef3c015f22241100000018c6208c6318c6200000037bde67bdaf7bc123f1100000037bde773daf7bc10000002f7bc6f7b9ef7a023f100000037bde77bd2f7bc10000003bdee7bde37bde323f111133300000001110022200444200000030af2615e0c2bc025f000000318c6318c2318c00000001ef7b1ef7bdef7123f222220000003ffff5effbfbff110f33311440000002fbbf5f77bbeef014f3344000000000075dffbff77211f0000001ef7b5ef7bdef7013f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s18c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,18),(2,35)] 0 47 71 0x1bdef7bde8000020000001ef7b5ef780000023f0000002aeed75dda000020000000ff9f1ff3a0000025f55500000035fbf7efdb0000014f2200000037dff6fff30000012f1100000035fff6bffa0000215f41414140000003bbe7777cb8000015f51550000003df3f7efdb8000114f4441440000003df6b7bed3c000015f20000000cfa67d33a800000000003e67f33f99e000222f550000003f7df7effb7000012f1110000002f7bd6f799e0001000000373de77bdaf000023f150000003f7ff3ffd3f000112f0000003b50b77a12e00020000002e6ca5cd91b000025f = true := by
  decide +kernel

theorem seed18 : checkOwnerSeed 36 18 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s18c1).app ((Cheap.HC.of s18c2).app ((Cheap.HC.of s18c3).app (Cheap.HC.of s18c4))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,18),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s19c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 0 16 0x44000000025e77bd277bd0300000005ef73def73de0222f00000005ef325ef73d28200000006f7b5ef735ef0022f30000000617a4ef035677000000005ef719ef73ccf222f2100000003de379de71bde100000005af73ded73def022f00000003daf72de57b9e100000006f7b5ef735ef7022f440000000739d6d7946b6b000000003de77b5e73bda122f00000005ef73daf73def200000007bde77bd677bd022f200000003cef7b8e77bdc300000005ef73def73def022f00000002dcf7bd667bde100000005ef73de773def222f00000003caf7bdc57bde100000006bde77b5677bd022f51200000001ef33dce71dee200000003def7ade77bd6022f00000001cef7b9e75bdc300000000f735ef731ef7022f44000000000ff6fff77ebf211f3333000000000036eff77fbb211f00000003ef35c2475e7b117f333500000003fbd7fff7bffc210f400000003ffe7fff7bffa213f34400000003ffe5fff7bffb213f2400000003ffe7bff7bffb213f32200000003bff7f7f7beff014f5300000003dff7fbf7bf7f014f3400000000fbf7fff7afff210f14000000007fe7fff7b7fb213f33333300000001ef4192f7a4c9112f3400000001ff67fff7dff0213f22400000001dfe6fff7dfbe211f322144000000017ef5fbf7cfdf212f0000000183060c1010600000000017ef5bbf7cfdf222f22400000001da66d3769bb4000000000f9d7ceb655f3321f2400000001ffe7eff7dffb213f2300000001ffb7f7f7dffe214f33454000000005ff6fff7d7bf211f34000000001bf7fff7ddff210f3333300000001ef6186f790c3112f4114500000000e7f7bfb5ec00311f344400000000dfd6fff7efbc211f334400000000ffe7fbf7effb213f333344000000000016fff7efbd211f00000000ef53daf7aded112f45000000007eb7fff7f7e0214f4000000007f67fff7f7f0213f33344144000000001624583162c52000000006cd1b366c59b022f22000000007fb7fff777fe214f333000000006e73de7735ef112f5115000000002ef5fbf7ea00212f3324000000001ff6fff7fbbf211f44000000003fe77ff7fbfb213f3333440000000007e7fff7fb7b213f440000000003e7fff7fbbb213f3000000002f725ef7b92f112f343344000000001ff6dff7fdbf211f322000000001fe7ffe7fdfb213f22000000001fe7fff3fdfb213f33000000000773dee3bdef112f000000000735ed53def01000000000e73d6f73ce0022f11141000000000fb67ff3fe98211f000000000d16e9f74eb820000000006d7b7b5bcec321f24000000000fb5fff7fefe215f24142000000000bf6dff6feb7211f0000000007b5ef73daf70000000000f73cef7bcef222f000000000ac6f795667b0000000000f73d6f7bcef222f000000000ef7b9e77ade3000000000de77bd6f6bd022f000000000dd5eee7767b0000000000fb6fcb7ecbf321f000000000ef7bd677ade30000000007b5ef73def7022f14221112220000000006f7bde37ade012f11000000000ff17fc2fe5f1000000000bd3ded6f6f7021f414000000000ff7eff6dcff315f111410000000007f67ff3fe1f211f40000000003f6fff7febf011f41414440000000000b6fdb7ecaf311f3000000000f15c246de2b117f30000000007b7fff7ff78214f33240000000007f6fdf7ff3f211f322000000000777ffe7ff7d014f440000000007f6fff3ff3f211f3420000000007b7fff7df7e214f334000000000007fff7ff7a213f000000000733dce39d6e112f2330000000001f6fff7ff9f111f330000000000f6fff7ffaf111f311000000000054dee2ef75300000000006699f7ccf3223f00000000001774b7a5f530000000000665f72fb97221f334124000000000075ffa7fd77011f42140000000000779ff4ffe7011f331100000000006799f7cc732000000000055dee2ef75323f000000000017f4b7a5b530000000000665f72fb97221f30000000000725eb6bd27112f33000000000036fff7ffbb111f23344000000000006fdf7ffbe211f3112000000000007fee7ff76013f1322000000000006fff7dfbe211f33000000000003dce39dee112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 16 22 0x50000006ffff7ffd20000314f340000005ef7b5ef53def000000007bdeb7bdc77bd8322f0000002f7b465795a728000000073ced7b9c77bdc322f0000002def61d6d7b5eb20000007bdef5bdc77bde322f0000001deb70ced5bc6700000007bdef79dc77bde322f0000002def63c6d7b5eb20000005ef7b5ef53def7022f220000002def63d6d7b5eb200000077bda733d6d79d122f30000000bdeb6bdc65b5e30000000def73ced6b9e7222f23320000006b7f95c7d6ff2b117f550000003efff7ffa00000311f443510000007fcff6ffe7fe00211f3251143300000042321190848464000000074df86fd27e9bc321f5231330000003e9de4efa77d3a20000007cb7e5bf25f96e321f440000001cf3a39e6473ce00000007fbe33f7c7fef8124f0000004fba75d3e69f741000000765fb0fd87ecbf321f230000007fdff6ffe7ffbf211f230000007fffb77fe7fffe214f5130000005fffe7bfe7fffb213f3220000007fbff7f7e7feff014f00000016fec37b65bfb210000007df3f6f9e77cff023f33000000005f92fcc7e6bf200000000bfe5ff67eb7f121f3431433000000003ef5f7e7b77d111f33332343443000000000025ff67fb7b111f33000000000015ffe7ff7d111f00000025ef4012e7a409112f500000037fff7fff20000314f4410000003fdff6fff3fc00211f5111330000002fe7f7f3f3f800313f50000003ff7f7fff2ff00314f50000003ffdb7fff3ffc0214f35140000001fffc7fff3fff8213f300000031db363b63c76c00000002fbfc4f7f1beff124f110000003fcfd779f2ff3f30000001fff537fe27ffd124f5130000002dc7661b71db8e100000037abb55de2ef57021f5230000001fffe7fbf3fffb213f3130000003fffb7ffb3fffe214f5320000003fdff6ffe3ffbf211f120000000fffe7fff2fffb213f34300000000ffe7fff3effb213f333320000003545525aa2ad2d112f4350000001effe7fff5e000213f10000001fbfb7fff5f800214f350000001ffbb7fff5ff80214f50000001ffeb7fff5ffe0214f322111440000000b162458b162c4100000011e3c78f143c78322f130000001fffe3fff5fffb213f000000135f90fcd5e6bf20000001ef1f58fb47de3321f130000000dfec6bf617fb120000001e5de72ef5977b023f3220000001f7ff7eff5fdff014f220000001fbff7f7f5feff014f540000001ff7f7fef5ffdf014f230000001fffb7ff75fffe214f120000001fffb7ffd5fffe214f51400000007dff6fff57fbf211f4300000003ffe7fff5bffb213f333333230000000caa61865530c3112f444451100000007eff6fff6de00314f50000000ffbf7fff2ff80313f1130000000fddf7fbf6ff40314f5140000000fdef6fff6ffa0211f3130000000fffe3fff6fffb213f130000000fffe6fff6fffb213f230000000fffb77ff6fffe214f21143000000071cf38e70c73c00000000beeb5d752fbad123f540000000ff7f7fef6ffdf014f5140000000fdff6ff76ffbf211f2220000000fff77ffa6fffd314f110000000fcfd7f9d2ff3f300000007ff56ffc2dffd124f5140000000f33e799f4ccfb20000000bbdd5dee0ef75323f00000006ddf7dbb67b77100000005ffe6bff457ff324f333330000000c28725e143d2f112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 22 27 0x44310000007fbfb7fbf7f800214f45330000006ffb77fbf7df80111f300000068d18342851a3430000003f7ed5fbf7efdc122f21340000007fdfb3fbf7ff7e114f240000007ff7f6fbf7fdff113f240000007fffb77bf7fffe214f240000007fffb7dbf7fffe214f320000005f33e798f7ccfb200000037e7d3f2e5f9f6123f340000007fffb7fbd7fffe214f333340000001f7ef5fbf5efdf112f333333300000035ab525ad5ad2d112f550000003efff7fdb00000311f4455500000039ef33dcf79c0020000007bce57bde72a00122f00000035ef53d8f7ade020000007bde77bde77bd0322f140000004bdcf525e67b9210000003def719cf7bccf222f140000003bdce38de671ce30000005ef7b5ad73ded7022f30000006d3bd67495eb3b00000007bdef7b5e77bde322f240000007bde7739e73b9e300000077ade779d6f7bd022f51100000073cef7b8e77bdc30000003dcb73dce5bdef022f00000035ef53d877aded20000005e37b5ed13def7022f5200000039ef33dce79dee20000007bdef7bde77bde022f00000000b7b5e553def3000000001de77bde71bde122f0000000007b5ed73def70000000000ef7bde77ade322f300000033ef75e067defb117f50000002ffff7fef00000313f44445550000007f57f7eef7fc00114f551130000007bcfd6fef7f600111f5530000007ef7f7feb7fd00311f51330000007ff9f7fcf7fe40113f0000004fd676b2f59fa020000007bbed5fee7f760121f30000007fffb7fef7fff8214f32300000008fc447e223f1120000007f1df68ef7c77f123f531430000007ff9f77cf7fe7f113f3240000007fffb7fcf7fffe214f55141244000000251d20e8474a3a00000004bde56f27797bc121f51200000057cfa3e695f3ea20000007f1df78eb7c77f123f0000007dcbe65e62fb9720000007bbfd5fee7f77f121f00000017cfa3e6d1f3ea20000002ff977fcb3fe5d123f5330000000bffd7fef6f7ff111f3300000007fdf7fef77f7f113f34300000001fdf7fef7df7f113f333330000003844325c221d2e112f44550000003bfff7ff768000314f550000007cfff7ff37c000311f550000006feff7ff73fe00313f325330000003ffbb7ff76ffe8314f32140000005fffe5ff77fffb213f22140000003ffbf6ff76ffef314f521340000003feff77d76ffbf314f5140000005fffe7bf77fffb213f35240000005fffe7ef77fffb213f5130000007becb77d17efb2000000059fbf33d7767ef124f3333000000003fe7ff77fbff111f3333333300000019ef300c779806112f44555150000003b7ef5fbb78000212f35000000525e96f4b7a00010000006e7b77dbb6d000321f10000007fbfb7ffb7f800214f450000007ffbb7ffb7ff80214f0000001ff5f3feb67fc030000007fbda7f7b5fec0124f30000004fd636b3b59fa82000000747fa3fd17e8f8321f0000003e7ed7cf96f9f830000007fb1d7f637fec4124f140000007fffb3ffb7fffe214f140000007fffb7dfb7fffe214f530000007fdff7fbb7ff7f014f00000057f9f2fd375fe710000002ff7d5fcb2bfdf324f3130000007fffb7ff97fffe214f320000001fffb7ffb5fffe214f5514320000000efef7f7b6bdfd111f33300000001ff77ffb7dfdf113f300000000fff7ffb7edff111f333000000000017ffb7fdfd111f3000000312913d8948dec112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 27 31 0x4555530000007bdef7bde70000012f351300000035ee739af70000000000039dcf79de64000322f42400000056a534ab529e0000000007bd6f7bde77b00322f0000005bdaf7ade77b8010000006f7bd6b7b5ef00022f00000077b9a73bd4d78000000007bdcf7bde77bc0322f55331333400000079def7bce77bc0112f0000007bcea7bde75bde100000077bde73bd6f7bc022f2211400000039ef539cf7adee0000000799ef3bcc77bde322f0000006d7bd636b5ef3b00000007bdef6bde77bde322f4400000037ada71bd6d38d00000007bdef73de77bde322f53311221240000007bdef5bde77ade012f0000007bd6f73da37b9e10000006f7bd6b7b5ef7b022f000000399cf79cc27bce30000001ef7b5af73def7022f00000013cef7b9e57bdc30000000f7bd6a7b5ef73022f3144200000001ab300cd518062000000035ef7b9a77bdc122f00000003dee5bde732de100000001ef739ef7bdef022f2200000000ef339cf78dee2000000005ef7bd276bde322f3440000000015c512c2e6890000000005e77ade733d6122f3311144000000001ef7bde77bde012f1140000000005731cf2bdae0000000001ef6bce7795e122f344114140000000000b7bde75bde112f000000000077b5e67bd210000000000739ef7bde7222f00000000000739d6f7bc00000000000139ef7bded222f000000000007bff7fffe215f0000005890e23db121d4117f34445530000007eefb7dff7fa00114f30000003f7eb5dbf7efd820000007bf7a7dfb77ef8122f3240000007f7ff7cff7fdff014f551220000007ebff7d5f7faff114f333400000001ffe7dff7dffb213f3333300000019ef33ccf799e6112f34550000006dfff7eff3c000313f510000005f7fe7eff7f000213f4510000007fcff6eff7fe00211f4330000007fddf7eff7f7c0113f3230000007fdfe7eff7f7fe113f30000007c73e28f14f8e730000002ffd76ebf75ffa121f240000007f7ff76ff7fdff114f22340000007f7fb7cff7fdfe114f2240000007fdff6e7f7ffbf211f300000074bfa5ed27e97f30000002ffd77ebb75ffa121f320000007fdff7efe7f7ff113f3320000003ffdf7eff37ffb111f330000000fdff7eff6f7ff113f33300000000069124c1a64d0000000000577ebf75f7a121f000000000392ecd7e6bf20000000001f7cff67fb3121f330000002d456246a2b52b112f0000003ffff7f7f00000314f44430000007feff7f7f7fa00113f30000007ffdb7f7f7ffc0214f22211430000003f3f77e7f6fcf0114f221130000005fbfe3f7f77efe114f33340000007fdff4f7f7ffbf211f230000007feff6f7f7fbff113f521230000005fbff377f77eff114f2340000007fdff6b7f7ffbf211f3520000007feff7f6f7fbff113f520000007feff7f7b7fbff113f320000000fffb7f7f6fffe214f5400000003eff7f7f7bbff113f333333330000002d6d6016b6b40b112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 31 38 0x2240000003d4753dee3b00020000006f7bd6b7b5e000122f00000039af131cd79d800000000677a56f3b56f70122f0000006b7b9675b5ef3810000005ef795ef73def0022f0000006f72d6d7b16f7810000003def53def7bdec022f00000039ef13d8f79dec200000077bdc77bd6f7bc022f310000004aa594e552de7000000007bded7bd677bdc322f510000006e7bd6b715ef58100000076bdc77b56f7bc022f0000000dc753dee2bdec2000000073dc77b96f7bc022f31000000000553deb6bd6c20000000003d675b5ef38122f000000000353def7bdac20000000001c77bd6f7bc022f0000000000d4f7b5ea681000000000053def7bdec022f0000002b7f17db56fe2c117f330000003dffe7ff700000111f2440000003dee43def72c00000000076ade77b56f600122f00000072b067795077b010000003def63def7bde0222f140000007bde85bde76ad830000005ef7a5ef73def0022f1400000046f3a5a371d6d000000007bde653de73b9e322f00000052bde64956f33410000003def63def7bdee022f0000005ef7a5af73ded6000000077bde76bd6f3bc122f00000036bde75356f7ac10000007bdee7b5e77bde322f30000003def63daf7bdee200000077ade77bd6f7bc022f53100000073cee7b8e77bdc30000003dcb63dee5bdee022f0000005e37a5ef13def600000003def63de77bdee222f20000007bdee3bdc771de300000057bde76bd6f7b4022f0000003dab63dec5bdee20000007bdee7bde77bde022f00000001d6e7b5e35bda300000001ab63ded59dee222f340000000007e7fff7ff7a214f300000023ef25c247de7a117f435130000007b5ff2ffd78000111f355350000007d77f3bfd5c000111f351350000007f2ff37fd3f800111f0000001dcf734ef7bc0010000007bdef3bde77800322f330000007996f3bcc77b0030000003de773def7bd00122f0000006f7bd2f7b5ef0000000007bdaf3bde77b80322f330000007bdc90bde74a4030000003dc573dee3bdc0222f0000003dc763dee3bdee200000077bde37bd6f7bc022f0000006e7bd2f735ef7b00000003def72def7bdef222f0000003def721ef7bd2f20000006bdef3b5e77bda022f220000003cee73dc773def20000007bdeb3bde75bde022f0000006f7bd2f7b5ef7b00000003def73deb7bdef222f0000003ded72def2bd6f10000001ef7b1ef73def7022f00000003d6d1b5e36ada300000005ef33def71def122f332114400000001ef73def7bdef012f34000000002b92f795cd7b000000000cf73dee7adef122f333330000005991e2bdb323d5117f44242342430000006fff35fff7bff0114f0000004fd634b3f59fa820000007fbbb5dfe6ff70121f2140000003d4305a864f50c200000066efd4ddf79bbc124f30000007fffa5fff7fffe214f30000007dcbe41f72fb97200000066f735b9b5cdee021f0000003870e1c3870e1c00000000b162458b162c520000006cd9b146c59b36332f340000007f7ff5eff7fdff014f220000007fffb5f7f7fffe214f340000007fdff5fbf7ff7f014f320000001bef717de66fbd00000002ff7d5fcf2bfdf324f33333144000000007ef5fbf7e7df212f33144000000001ef5fbf7eddf212f3333144000000000035fbf7efdb212f3300000001ef0180f780c0112f30000003fdff6fff00000111f300000077dff6fff70000111f320000007bcef6bde77a0030000003def72def7bc00022f30000006bd676b5e37bd030000001def72cef7b9e0222f200000073ced6b9e77bdc30000003def52def7bdec222f00000035ef50daf7aded20000007bdef4bde77bde322f00000035ef52caf7aded20000005ef7b4ef73def7022f1200000035ef52d2f7aded20000006f53d6f7a1ef7b122f220000006f52c6f3a1677b100000037bde65bd6f7ad022f0000006bd6f6b4e37bda30000003def72def7bdef022f0000001def72ce77b9e720000006f7ad4f7356e7b122f320000003cee72de673def20000007bdef6bde77bde022f0000000bdeb6bde65b5e30000000def72def6bdef222f00000001de763de71b9e300000000f7b4ee73def7022f4000000000ff6fff7febf211f333000000336f54e266deab117f3510000005bffe77ff78000213f30000005ebef777b7b80030000003fadf76ff37800121f430000007feff77ff3fe00111f4330000007febf77ff3ff80111f30000007fffb77ff7fff8214f32140000005fffe57ff7fffb213f5140000005fffe73ff7fffb213f3340000007fffb77df7fffe214f2140000002fcff578f6bf3f30000007beeb77cd7efba124f0000005abed57687b57d30000007dcbe65f52fb97221f5553114420000003bef777de6efbd114f0000003dfcd73f92f7f330000002a7ff54ff3a9ff124f0000000891224481122400000001f7ef57bf5efdf222f3200000003ffb77ff7bffe214f3344000000000fe77ff7fefb213f3330000003983311cc19cce112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 38 44 0x3bd6f7bde0000030000003de773def00000222f50000006ff7f7fff20000314f340000005ed725ef63d60010000003de773def7bd00222f0000003de733def7bd0020000005ef7b5ef73de00022f50000005af7956d73de0010000003de7525ef7bd00222f0000001ef7054f73860010000007bd6f5bde77b00322f0000007bd6f79de77b0030000003de773def7bd00222f0000003de773cef7bd0020000005ef7b5ef73de00022f0000005ef4b5e7725e0010000003de773d6f7bd00222f00000056f7b5ab73de0010000003de773daf7bd00222f0000007bd6b6bd675b0030000003de773de77bd00222f0000005bd2f7adc57b0030000003de773ded7bd00222f430000002b7715c356fe00117f4444550000003fbbf7fff6f800315f0000003dcb73def7bc0020000007bdaf7bde77800322f1000000677352f3b1ad0010000005bd2f7ade57b00322f40000003daa73ded5bd8020000007bdaf7bde77b80022f0000002e7bc6d735ef00100000077b9e77bd6f780022f0000006f7a92f7b54f0010000003deb73def7bd80022f0000007bdaf6bde77b8030000006f7bd6f7b5ef00022f00000075b9e77ad4f78000000007bda773de73b80322f10000006f7b92f5b5cd0010000007bdaf7bde77b80322f40000000ef3b5e773de8000000003deb73def3bd80222f0000000c7b46f635a70000000001bdaf7ade57b80322f0000000779d2c7b46d00100000003da773de73b80322f000000027ad6f3352b00100000001eb73def7bd80222f000000007bd4a7b5ee00000000000eb73def7ad80222f000000007bd6f3b5e7001000000006b73def7b580222f414000000001bd6e7b5e9001000000000b73def5b980022f0000005890e23db12180117f4443550000007e7df7ffb7f000311f0000007bccf7bde77a0030000003ded73def7bc00022f5100000067bd2773d6d78010000002dec73d6f73dc0022f51100000073b1a779d0d78010000005ef5b5ef73dec0022f1400000076bdc67b56f70010000006f79d6f7b5eb40022f200000077bdc57bd6e68010000005cf5b5ee73dac0022f00000067bca553d6568010000003c6d73de37bdc0022f200000077bde36bd6f18010000005ef5b5ef73dac0022f130000006f28c6f795674000000007bdc7735e73b80322f0000007bdcf7b9e77bc0300000077bde77bd6f780022f00000057bdc52ad6e68010000003ded73def7bdc0022f0000005ef1a5ef71d6c000000007bdcf7bd677bc0322f1000000799cf7bcc77bc0300000077b5e77bd2f780022f5100000073bd6779c6b78010000007bd4f7bde37bc0022f31100000003ccf799e67bc0300000007bde753d6f780122f000000013d677b969780100000000f5b5cf73dec0022f11000000000ce3bde770c03000000000da773d6d680122f0000000001a779d0d7001000000000573def7bd40222f40000000001f6fff7ff80011f000000236d15c246de00117f53515350000003d7af5ebd00000112f444510000007f9ef6fff7f800211f33150000003fcef7fbf6fe00314f4250000003ffcf7fff6ffc0314f255111511440000003bfc55fe66ff20113f50000007ffea7fff7ffe0214f220000005ffee3fff7ffe0213f320000007ffeb7f7f7ffe0214f3531220000003f7ef7efb6fde0314f5520000007fdef6ffd7ffa0211f50000001ffaf7fff5ffe0210f311440000000f7ef5fbf6efc0212f3330000002d2863d694b5e0112f2550000007aff77ffb78000311f550000007cff77ffb7c000311f550000007ebf77ffb7f800311f40000007a5e77bd27780030000003dcf73def7b800122f40000003de773def7b90010000007bd677bde77b00322f0000003deb739ef7bd8010000006f7b56f7b5ef00022f410000007bdc773de73b8030000003ded739ef7bdc0122f21000000356f63dab7bde0100000077bd677bd6f7b0022f0000003caf735e57bda000000007bde73bde77bd0322f0000003dcf72dee7bde010000006f7b56f7b5ef70022f10000003dab725cd5bd2020000007bde77bde77bd0322f00000039ef33dcb79de020000006f7b56f7b5ef70022f5100000038ee635c7335a010000001ef734ef73de70022f500000005eb735ef53da0100000003ce77ade77bd0022f000000025e36bd271b50300000001ef73def7bde0022f00000000ef73def7a9e01000000007b56f7b5ef70022f333000000599162bdb323d0117f3444531330000007ddbb7efd7bc00312f550000007fedb7ffb7fe00114f4350000006ffbb7fff3ff80313f333140000007fdfb4fff7ffb8211f215400000067b734b9e5cf6810000003e9db4efa77d38221f520000007bffb77ff7eff8014f0000007fffb7bff7fff8214f332220000003fff97fdf2fff8314f0000000dfe86fe637fb020000007ebf375e97afc8123f55122000000346891a3468d1820000004993264c913260100000071e3878f163c78332f55111140000000a142050a14280000000071e3878f063c78322f53351111142220000000b162458b162c02000000254a952a50a950322f0000000387061c3070e010000001d7ab5ebd5af58322f00000003ffb7fff7bff8214f00000000a102850214280000000017eb5fbf7cfd8222f344000000000fb6fff7feb8211f33330000003983301cc19c08112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s19c7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,19),(2,35)] 0 44 71 0x35500000036fff7ffb00000311f44550000003eeff7ffb00000311f351250000003dfde7ef700000011f431350000002ffff77ff00000313f452150000003edff6dfb00000311f3550000003efff7fbb00000311f4400000013c85509e00000212f1100000053ade779d4000000000005ef7b56f700000122f00000007f3a507440000200000058d8e27db00000127f520000002bffb7fff60000315f00000025ee73daf6000000000006d7bd677b40000122f30000006b9eb6bde60000300000067bde77bd60000022f0000006bdaf7bde6000030000006f7bd6f7b40000022f250000002ffdf7eff60000011f331220000006effe7ffb60000311f1130000002f7bd677b0000010000000ef7b5ef720000022f000000693902f7f20000217f000000677bd6f7b40000000000063def7bde60000322f4400000073ced5bde70000300000035ef73def70000022f112200000077bff5ffe70000011f5500000076fff7dfb70000311f5500000037fff7eff60000315f400000073deb6bce70000300000035ef73def70000222f00000075bdc27ad60000000000073def7bdc70000322f5555500000073def7bde70000012f4000000636f95c6c60000117f5500000078fff7ffb78000311f551500000079dbf7efd78000313f550000007bfdb7ffb78000015f5550000007bfe77ffc78000015f550000003afff7ffb38000311f000000591c73e3b20000200000078d8e77df18000127f0000003dfff7fff00000314f4550000007ceff7ffb7c000311f434000000715f90fcd7c00020000005dbef5f7e78000021f4344430000003dc7719ee38000112f31150000007e5ff6ffb7e000311f50000007efef7ffd7e000014f33211520000005efef7b7b7a000311f5150000003effb7fef6e000314f50000007effb7ff77e000214f520000003efff7ffb6e000314f4500000002fff7ffb7a000311f000000681663340320002000000146c518a362000122f443211440000005f5fe7bff7c000310f550000006f6ff7fff3f000313f5211540000002f77f5fef6b000314f210000007f5f76fff7f000211f34450000007f7fb7fef7f000214f0000002346851a24600010000007c79f3e7c79000322f0000002f3b71dbc2d00010000003e6df76fb37000321f51000000035ff6fff7b000211f0000001d4773cee3b000112f0000003fbff7fff00000314f100000077bfb7fff70000214f511150000003fabb7ff76f800314f550000006fbbf7fff3f800313f410000007fbf97fff7f800214f3220000005fbfe6fff7f800213f510000005fbfe7dff7f800213f0000005abd657ab6b80020000007db3f6f9f77800023f550000000fbff7fff1f800313f1500000007bff3fff67800314f300000003808081e04000200000034aa525a552800122f45150000006edff6ffb60000311f50000007bdfb7fff78000214f10000007ddff6fff7c000211f51150000003f9fe7fff4f800314f550000006fcff7fff3fc00313f410000007fdf76fff7fc00211f550000006fdfb7fff3fc00313f000000769fa5fda7ec0030000007dcfe67f73f800021f320000007fdfb6fff7fc00214f10000007fdfb77ff7fc00214f410000007fdfb7f7f7fc00214f10000007fdfb7fdf7fc00214f51220000003fdfe7fef4fc00314f51150000003fdfe7ffd4fc00314f4551100000001dbf7efd7bc00312f500000001dff7fff3dc00313f3000000298b2254d59400112f4451350000003bebf7ff768000314f50000007defb7fff7c000214f2515200000037ef76fff6de00314f4510000007fcff2fff7fe00211f30000005f23e789f7cc0020000002fcfd7efe3f600023f520000006feff7fdf3fe00313f51120000003fcff7faf6fe00314f5500000003cff6fff7be00211f43300000019ef33ccf79800112f = true := by
  decide +kernel

theorem seed19 : checkOwnerSeed 36 19 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s19c1).app ((Cheap.HC.of s19c2).app ((Cheap.HC.of s19c3).app ((Cheap.HC.of s19c4).app ((Cheap.HC.of s19c5).app ((Cheap.HC.of s19c6).app (Cheap.HC.of s19c7)))))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,19),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s20c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,20),(2,35)] 0 0 21 0x5100000077bff5ffe70000211f44351150000003fefe7ffe4fe00314f50000007ffd77ffe7ffc0214f3210000003fff57ffe7fff0213f3240000007fdff7fbe7ff7f014f30000007a864750c1ea192000000377fb6eee6ddfe324f220000000fff77ffe6fffd214f33200000003ff77ffe7bffd214f333300000071cc77b8e63bdc112f4333333220000003bdef7bdeb7bde112f352150000001cf7f7bfadc000311f10000001fbff5ffedf800211f343211430000001f7fc7bfeddff6213f3512400000017fff6dfecdfff314f33130000001ec7f63ea1fd8f100000013f797bcede7ef021f5120000001fbff5ffcdff7f211f320000001fff77ffe5fffd214f333332000000198ee79cc573ce112f350000000dffd7ffeec000213f4450000000ffd77ffeeffc0214f35130000000cede76f2a79da300000006bf25f9aecd7e221f3220000000f7ff7efeefdff014f350000000ff7f7feeeffff210f120000000fff77ffeafffd214f33332300000009d4e7acea73d6112f4455100000001def7bdef4000212f00000005fff7ffef7fff116f3333333300000003def7bdef3bde112f3333333300000001def7bdef5bde112f3300000000ffd7ffefeff7114f13000000005ef59def73ce20000000077b5ef6bd6f7022f1000000005ef79dee73ce2000000003da77bced7bd022f4444444000000001ef7bdef73de012f3000000006fd5f7eef3f7114f3333333000000001ef7bdef7bde112f34000000001f57ffeffdfc214f44000000001fd3ffeffdf7213f4000000001ff5ffeffd7f211f44000000001fd6ffeffdf7213f44000000001ff57feffd7f211f224000000001fd7bfefddf7213f24000000001ff5fbeffd7f211f34212000000001777fbaffddf013f22122000000001df3f7cfddbf212f344000000001f77ffefedfd214f44000000001ff5ffeff97f211f44000000000ff5ffeffc7f211f440000000007d7ffeffd77213f440000000003f5ffeffd3f211f440000000001d7ffeffdd7213f34000000000015ffeffd7d211f3000000001ed0398f681c112f2222330000000000f5ffefff6f111f1000000000057ffeffff7114f2000000000017ffeffffd115f3334412000000000003f7efdbbe212f3000000000007bdef7bde112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s20c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,20),(2,35)] 0 21 29 0x355000000fafff7efaf8000311f2211200000007bde76bcef7bd00000000ef7b5ef6adef7122f223000000bb9fd5cfeee7f7114f4434333333330000006bdef7b5ef7bda112f45155000000f9fbf7ebcf8000312f33000000ffff77fbeffff0214f33333200000003ff77fbef9ffe111f3330000007bde77b9ef3bde112f110000007fbff5fde00000211f444455333000000bbdff77deeec00314f3234000000ffbfd5fdefff7c211f322000000ff7ff7edeffdff014f34000000ffff77fceffffd214f532000000ffbff5fdafff7f211f333333000000595ed7acaf6bd6112f3000000bffff7fee80000314f444324000000ffff777eeffffd214f3240000009ffb73de6e7fed3000000fd77778eeff5dd124f000000fe56f72a6f95bf0000000bffbd7f8effef7223f3333333300000033def718ef7b8c112f31000000bfffd7ff680000213f435123000000bfefb7ff66fe00314f513000000fb96d4be65f7202000000f6beb5fd2fed60321f000000ffff77ff6ffff0214f221330000003fffe3ff6cffff314f3224000000ffbff5df6fff7f211f30000005bf9f37f276fe710000002fdfb5fb66bf7e324f33200000003ff77ff6fbffd214f333330000003bce739d6739ce112f4335000000fffe77ffafffe0214f23000000ffff73ffaffffd214f333333000000001f77ffaffddf113f330000007bdef3bdaf79de112f451000000bfbff5ffc80000211f355000000bdffd7ffcfc000213f432211000000afff57ffcbfff0213f214000000bfffd3ffcffff7213f3223000000ffbff5dfcfff7f211f3514000000bfffd7fecffff7213f3343433000000033ff1ffcfbe7f111f33433000000001ff1ffcffc7f111f33300000039de739ccf39ce112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s20c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,20),(2,35)] 0 29 37 0x34435133000000fd9fe5ff6ff800111f43000000162c40b162c58a2000000f9f3e6cf8f3e7c322f322000000ffff67fdeffffc214f512000000bee2c7dc4afb8a00000007fbea7f745fefa124f120000001fffc7ffedfff6213f4400000007ffc7ffef7ff6213f14000000007f67ffeff7fc214f3330000007adae6bd6d735e112f2220000006bceb3b5ef5a003000000bdef73dee7bc00122f000000f7bde37bcef78000000007bdcf3bdef7bc0222f11000000bde773dee3bdef00000007bdef3bcef7bde222f100000015ad635ac4b5ad10000001bdef2bded7b5e222f33333000000a7edd3f6e9fb74114f33000000ff9ff5ffeffc00111f20000007b9af5bdcf7b802000000def3b5ef6bde80122f1110000009ce731cc639ce710000007bdef5bdef7bde022f3333000000bfcbd5e5eff2f7114f44353000000bfbff6ffeef800314f43234000000bfffd2ffeffff7213f3334000000ffbff4fbefff7f211f30000007d3fb69fcf4fef1000000bffbd6fdcffef7223f333333000000739ef2b9cf79dc112f51550000007dfbf76fc00000313f43000000effff77fea0000314f35000000fefff77fafe000311f55000000f38de779c6f40010000007bde773def3800022f5000000f79ce77bcef7a010000007bdef73def7bc0022f000000bcef635e67b5e000000007bde773def7bd0322f00000037bda71bcef7881000000de77b56f2bdaf0022f31440000007bc8e73de473de2000000f7bda77bced3bc122f000000d7bce06bce76351000000bdef735ee7bdef022f21000000f6bce73b4e77bd10000007bcef73de77bde022f40000007bde761def3b5e2000000f7bde55bcef2bd122f000000f79de36bcef5bd10000009ef7b54f6bdee7022f30000008f5b9647adcf6300000007bdef735ef7bde322f3142000000f5bce778ce77bd10000007a9ef73d4f7bde022f000000f33da5788ed6bc1000000bde7735ee3bdef022f00000077bde33b8ef59d1000000ef7bd677adef7b022f0000006bd6f735cb7bda3000000f7bde57bcef6bd022f30000001bc8e73de473de20000000f7bd667adef73022f300000003567735ab3b9a200000001ef735ee7bdef022f0000000015e77bcaf5bd1000000001ef73def79de222f0000000007b56f6bdef70000000000ef73def7ade322f3444144440000000004f73dee7b5e212f4444440000000000f73def7bde012f40000000000646bce763510000000000773def3bd6222f00000046de23048dbc57117f3443000000e6af35b9afcc0020000007fe3f79fecfe00121f255550000007dfbe7bfedf780114f324000000ffff77b7effffd214f30000006e6f733b83dcde300000077f3b79de4efe7121f331420000001f6ff7b7eddbff113f33344000000000017bfeffff3213f30000006bcaf7b5e57bda112f3443000000fb87d49ee5f60020000007eebf7dfaefc00121f325333000000bbff55dfeefff0213f34000000ffff73dfeffffd214f33000000feaff756efabff1000000afffd7deebfff5223f320000007fff77dfe7fffd214f33333300000079ce739ce739de112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s20c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,20),(2,35)] 0 37 46 0x50000006fdff7ffe00000313f4455000000bfd7f7ffeefc00314f4422000000efdfd7ffebfc00313f22122000000fed7f5bfadfc00311f45000000ffdf77fdeffc00214f450000003fdff7ffeafc00314f43330000007b52d5bda96800112f455000000faeff7ffaf8000311f221140000003fcff67fefec00310f4335222000000bfebf7fd6efe00314f4430000007bccf7bdee7a00112f44351000000bf77d7ffeff000213f4325000000bff7d7ffeeff00314f355000000ffb7f5fbefff00211f455000000bff7d7ffafff00213f43330000007356d7b9ab6b00112f55000000befbf7ffa80000311f000000c77bd6e7ad0000100000073daf7bdef0000322f440000005b58f7adee70002000000ef7b86f7adc000122f55000000febbf7ffaff800311f0000005bc8f7adee7a002000000bd6b73dea7bc00022f555000000af51d257aced0010000007bd2d7bdef6b00222f0000006f79d6b7adef001000000f7b9e77bcef780022f4400000079d8f5bcee7a802000000def3b5ef6bde80022f0000003bd8f69dee7b803000000ef7bd6f7adef00022f000000e67bd6732def0010000005bd8f72dee7b80222f000000ef7ad6f3ad6f001000000f7b9e77bcef780022f52000000de32346f0b1e0000000007bdaf7bd6f7b80322f135000000677852f3a42d0010000005bdaf7ade57b80322f0000002f7bd2f7a9ed0010000001ef3b56f6bde80022f50000000bd8f7adee7b80200000007b9e77bcef780022f55511400000003daf7bdef7b80312f000000016b46f3a58300100000000f3b5ef6bde80022f445114400000000dad7bdef6b80212f55000000006bc6f7a5e7001000000005ad7bdef6380222f55114000000001af7bdef7b80312f000000b121d47b624380117f3130000007efdf3f7e00000112f451000000ff9df5ffeffc00211f35000000bff9d7ffefff80213f3335140000001fbdf5ffedff40211f330000007bd8f7bded7bc0112f335530000009ffcf7e7e80000111f4432000000fffe777fefffe0214f32000000bffed7bfefffe0213f54000000fefef7dfeffbe0014f3000000a3a41528e9474000000007e7af3de8efce0321f333300000039def71cef7b80112f4300000013701384cc20000000000ed7f67fb6fd000121f55000000efdf77ffebfc00313f000000fffb77ffefff80214f3330000008912244881224000000007efd73f7afdfb0222f551144000000152a54a940a540100000008d123468d1a30222f3330000007b5a77bdad7bd0112f43431000000ffafb5ffeffe00211f333000000ffff37fdeffff8214f10000007fff37ffe7fff8214f3330000007bceb7bde77bd8112f43435555000000afdf57ffabfc00113f000000e6b715f9afcd002000000bbf5d7eeef7700121f4333312000000ffbfd5ff6fff7c211f40000003fffd7ffebfff4213f11440000001fff57ffadffd4213f3330000007ad2d7bd697bdc112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s20c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,20),(2,35)] 0 46 71 0x44550000007eeff7ffa00000311f41140000007763d77fe00000117f431000000bf7f77ffe80000214f443145000000affff7bfe80000313f41000000bfff77ffa80000214f0000003b56d5bda80000112f551150000005bdef7bde00000312f5511510000004bdef7bdec0000312f35000000defff7ffac0000311f5000000dfdff7fbec0000015f155000000cffff7dfe80000314f50000009ffff7feec0000315f000000d7bde57bcc000000000005bdef7bdcc0000322f00000046de23848c0000100000006c7f05e4c0000227f344444444440000006b56b7bdaa0000112f3444444400000071def7bcef0000112f45215400000099fff3ffee0000314f343451000000fbbff5bfef8000211f3531540000009bfff3feee0000314f4400000079daf6bced0000112f25000000bd7ff7ffeec000315f0000000dfff7ffeec000015f000000dc1c76cba800002000000f563d77feec000127f100000078d670cae3a0002000000b66ff57f6ec000127f35000000af7ff7ffe80000313f443541540000009f6ff3ffee7000314f44452122000000fe6ff75fabf000311f355000000fe7ff7feaff000311f541540000001f7ff3ffe67000314f34000000394e779ce73000112f34444331000000ffbf77fbeff800214f443000000719ef7b8ef7800112f = true := by
  decide +kernel

theorem seed20 : checkOwnerSeed 36 20 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s20c1).app ((Cheap.HC.of s20c2).app ((Cheap.HC.of s20c3).app ((Cheap.HC.of s20c4).app (Cheap.HC.of s20c5)))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,20),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s21c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,21),(2,35)] 0 0 20 0x44550000003efff7ffd6e000314f33551440000007dfbb7efd7bf78212f3130000007fffb3ffd7ffef213f230000007ffef5ffd7fffb214f3230000007ffef7dfd7fffb214f355152142230000001fbef3f7567efb314f33344000000001ff3ffd7fcff211f43000000000fb7ffd7feef213f33300000036bda15b56d4ad112f410000003fbfb7ffdbf800213f40000002941420a505200000000036f7b7fd9bed00321f3321430000003ff7f5fedaffdf314f33130000002f3f979fc3cfe5100000037fbb3fdd1feee223f3333200000037a5e57bd2f6bd112f3333335514430000000dfbf7efdcbf7e212f33200000017bde77bdcf7bd112f4333000000030604181060c100000000dfbf6efdebf7e222f33333300000007bde67bdef73d112f444415400000006eef7dfde7a00314f323111400000007fbb3fddd7ee8213f3335400000007fbf7ff5f7fef014f544000000077ff3ffd77eff211f311111120000000064c193064c991000000013a74e9d3074e322f33300000006ada77b5657bd112f3300000003fef7ffdfbffb115f24333224000000007ff3fbdfeeff211f333300000000bde77bdee7bd112f20000000005123448d10010000000033e7cf9f3a00322f4000000003bb7ffdffb80213f4000000003cf7ffdffbc0214f44000000003f97ffdffbec213f44000000003fe3ffdffafe211f24000000003ef3ffdffbfb214f14000000003ff1ffdffaff211f21444000000003bf6efdfbb7e212f3000000001b66cb56dbb61000000003cf5e7cf3b79021f344000000003ff3ffdbfaff211f24000000003ff3ffddfaff211f344000000003fb7ffdfebef213f354000000001ef7ffdff9fb214f33333000000000037ffdffbe7213f30000000031c06bd8e035112f2222330000000001b7ffdfffcf114f33333330000000000e77bdef7ad112f333000000000033edddfee62000000000065efd6f7f3023f3344000000000037ffdfdfe7213f3330000000000276bded7b5112f33000000000033ffdffefb111f22 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s21c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,21),(2,35)] 0 20 29 0xdef7b5ef4000001000000f7bde76bc00000022f510000013ffdf7efd00000111f000001de7735ef1b9e000000000f7b5e66bdef700222f000000f7bd676bdef3b02000001def735ef5bdef0122f3000001ce7394e319ce731000000f7bde36bdef5bd022f000001ef6bd6e795ef7b0000001def7b5ef1bdef7122f44000000001fe7efddfdff114f330000005e12270917848b000000029e514e28a7945124f4445000001fefff7f79fe000311f0000019fbf73f7ce78003000000efbed5f7dbb800124f5333000001bfe7f7f5deff00314f3324000001fffef5f7dffffb214f3224000001ff7ff3e7dffeff211f355124000001ff3ff7e75ffcff114f3340000003f7ff3f7dbfeff211f333333000000d6b5e5635af6b5112f431000001f77ff3fbdf0000211f4433332000000c9fd913b9327f60000001bfb5f7f29efed7324f3333000000f73de77b9ef7bd112f5000000effff7fdc00000313f4443000001d2e0e17054b83a10000017f3fa79ddfcfee223f333340000003f7ff3fddbfeff211f3333000000f7b5e779daf7bd112f3445000001fefef7fedfe000214f55555000001ffb4f7f69ff800114f550000017ff7b7fedfff00213f3000001ff1db78edfc77810000017bf7b5fadefde8223f3352300000071f3879c5ce3e71000001da7ed3d69fb4fd321f354000001fffef7fe5ffffb214f3330000003fffe7fed8ffff314f333333000000b6b5a75a5ad7ad112f350000019ffff7ff5c0000314f4443533000001ff7fb3ff5ffef8211f3000000fa77d1be1df4ef2000001e5bf25f94fcb7e121f000000d2a6953409a54d00000013f59f24f567eb3221f224000001ff7ff3ef5ffeff211f3320000003ffef7ff5bfffb214f3333333000000d7b5a56b5ad6b5112f45110000019ff7f7fe9c0000314f3445000001ffeef7ff9ffe00214f3323000001fffef5ff9ffffb214f323000001ff7ff7ef9ffdff014f30000010af2615e0c2bc92000001ffadb7f517feb6124f520000007ffef7ff97fffb214f333333000000d6ade56b16f6b5112f4355000000bfbff7ffcef800314f5215000000bfd7f7fbceff00314f335333000000fce7e33f09f9cf3000000f72fb17dcbee5f221f322000000ff7ff7efcffdff014f331430000003fdff7fbcaff7f314f333333000000d7b5e36bcaf5b5112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s21c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,21),(2,35)] 0 29 38 0x43435313000000fdebd7efdfbe00212f30000008bf447a2dd17e81000001f47f83fd1fe8fc321f33551440000007dfbd7efd7bf7c212f333000000f7adc77bd6f7bc112f32423550000013ffbe7ffdcff80114f3224000001ff7fe37fdffefe211f314000001ff7fe3fbdffefe211f120000001fffa7ffddffee213f3333000000f7b9e77bdcf7bc112f22433333333000000f7bde37bdef7bd112f434333333333000000f7bde57bdef6bd112f00000053bd6669d0000020000016f73d6f7900000122f5555000000edfbf6efde0000313f455000001fafff6ff9f8000311f000001def7b0ef5bc00000000017adef6bdcf6000322f5553000001b77ff6ffded000115f0000017bdef4bdcf78000000001ef5bd6f79dec00122f33000001ffcff6ffd7fe00111f000000f7b5e67bdef7002000001ef73d6f79def00122f000001e77bd6f39def0000000017bdaf6bdcf7b80322f000001dee7b4ef53def000000017bdeb6bdcf7bd8322f0000017bdee6bdcf7bde3000000f7bde67bdef7bc022f000001cf3bd2e79def731000001bdef72ded7bdef022f000000cef724675b963300000017bdef4bdcf7bde322f000001799ef6b4cf7bde3000001af7bd6d79def6b122f000001ef73c6f699e77b1000001bdef72ded7bdef022f2000000ef7bd6f78deb7b10000007bdef6bdcf7bde022f31120000007539e63a94f79d20000005bdaf6adc57bd6322f00000017bd667bdcb3bd20000000f7bd4f79dee7b022f0000000bd6f6b5ca7bda300000005bde67adef7bd022f300000003bd667bdeb7bd200000001ef72ded7bdef022f00000001bde67bded73d200000001def6bdcf5bde322f00000000dee2bdcf61de3000000007bd6f69def7b122f000000005ed4bdcf62de3000000003de67a9ef7bd222f0000000006f6bdcf7b5e30000000005e67bdef73d222f330000000000267bdef7b92000000000016f79def7b022f44000000000012ffdffefd211f0000016243a0f6c48751117f450000017efff77fd00000113f33433000001fffeb77fdffff8214f24000001b3dfd67bdecf7c3000000fbafd775dbeebc124f3000001f66df336dd9b7e00000015ffea73f57ffab223f5240000017fffb77bdfffef213f320000001fffb77fddffef213f333333300000077b9873bdcc79d112f351000001df7ff3bfdc0000211f4000000efb777bbddd80010000017ebbf79f9ef800321f33000001fffe77bfdffff0214f23000001ff7fb7bfdfdff8113f35340000017fffb5bfdfffef213f521440000016a4b521a92d4960000000edf7673b5ddbee121f224000001ff7ff3afdffeff211f333333333000000d7bd252bde96b5112f351000001df7ff3dfdc0000211f45000001fdbff7dfdfc000113f55313000000fdbbf7cfdfb800212f330000019bfd735f8e6ff53000001fc7ef38fdff1fb124f322000001ff7ff7cfdffdff014f35340000017fffb7dedfffef213f333333000000d5bde34adef5b5112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s21c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,21),(2,35)] 0 38 46 0x3455000001bfcff7ffdefc00314f333510000007f5ff3ffd7fc00211f3000000124814090408002000000f785e37bd2f400122f4343422000001ff6fe3ffdffe00211f43333000000f7ad677bdeb600112f444344000001def515ef5b8e00100000075b5e73adef700022f140000019e76b5cf1bde0010000017bd6b7bdcf5b00022f000001dee734ef53de0010000017bd677bdcf7b00322f55000001def391ef59dc0010000016f73d6b79def00022f55000001def7156f5b8e00100000076b5e73b5ef700022f000000f7b5e33bdef50020000017bd6f7bdcf7b00022f4131000000e735e3739ef50000000016bd6f7b1cb7b00322f410000017996f7bc4f7b003000001de37b5ef1bde00022f0000007bd6773d8f3b003000001ef63d6f795ef00022f120000003735e57b9af60020000001cf7b5ee5bde00022f00000006b567535e3700200000003d6f7bdcf7b00322f4000000003715ef5b8a0010000000016f7b5cb7b00322f000000000753ded7ad0000000000015e67bdef500222f0000000006f7bdcf7a0030000000007b5ef5bde00022f0000008db457091b7800117f255000001eefbf7ff9e0000311f31300000177fbf7dfde0000111f1000001ff7bf3ffdff000211f3425144000000fdfaf7efdfbf00312f345000001fffaf7f7dfff80214f352000001fefbf7ff9ffd80311f4500000007fbf7ffdb7f80313f314000000003bf3ffdffa80211f000000e738e7739e7380112f25000001effdf7fede0000113f45000001fefdf7ff9fe000114f310000017fbdb7ffdff800213f32000001fffcf6ffdfffc0214f332000001bffdf7f7deffc0314f0000015ffca7fb57ff802000001efbdf7dadbef40323f33142000001bfbdf7f75efec0314f5514400000001a1468d1a344020000000c78f1e3c68f00322f3440000000005f3ffdffe40211f3000000e6bde6735ef700112f35000001effef7ffda0000313f4000001cf3e75f3cf90001000001be6cf76f9b7000321f33000001fffed7ffdfffe0214f000001fffee7ffdfffe0214f300000107f837c1de0fe00000001fecef67793fd80321f000001fffef7fbdfffe0214f31142000001bfeef7fd9effa0314f33331000000003eb7ffdffbe0213f3000000e73cc7739e63a0112f23435000000ffbf77ff9ff800113f514000001ff7773ffdffe00211f3000000aabd155e8aaf5030000015ffe27ff57ffa0223f300000169fd653f9da7f00000001f7ee74fdcfdfb0124f33355122000000fdfb77ef5fbf70212f551440000002c583162c18b10200000014a952a54a952010000001d3a74e9d3a740332f3511400000001fb77efdf9f70212f333000000f6b5257b5ad6b0112f4243435000001fffe97ffdffff8214f340000017fffa7ffdfffe8213f35511440000016ffdb6fedbff68213f3340000017fffb7bfdfffe8213f350000007ffeb7ffd7fff8214f33333300000077ad863bd6e718112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s21c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,21),(2,35)] 0 46 71 0x341444555550000007bdef7bdc00000012f000000edfd57edc00000117f34343400000113c89489c00000200000063bce771d00000122f000000a7bde773c000000000000bdef73dec00000122f550000013ffbf7dfd00000011f1000001a96b52d690000010000013bdee3bdc80000322f5000001befff7ff980000311f12122000001bbffd7fed80000011f1000001ad6b52569000001000000b6bde77b580000022f550000013ffbf7dfd80000011f55000001befff7ff180000311f20000003af8c75f180000215f55000001cefff7ff9c0000311f3421000001df7fe3ffdc0000211f55000001defff7f79c0000311f300000143c680b1c000002000000c73c67739c0000122f45155155000000e3bde779de0000212f000001ebfff7ffde0000116f355000001d6fff7ff9c0000311f3355000001f6fff7ef9f0000311f000000401277240900002000000d7bdc66bde0000122f355000001fafff7ef9f8000311f000001a3f3a5074f80002000000c9bd57e99b0000127f315550000003dfbf7efdb8000313f000000a1f9877543c0002000001cdbf579b9b4000127f510000015effb7ffdc0000213f1000001f6fef7ffdf0000214f3550000017effb7efdfe000213f5115000001befef7dbdee000314f1150000000efbf7df9ee000311f00000112c89489c440002000000d4b5e76a5ae000122f3444000000b765b3addd600010000017e6bf7df9ef000321f3210000017f7eb7ffdff000213f441000001ff7ff1ffdff000211f3341111150000007f7d97ef93f000114f33000000f70ce17bc67000112f44451000001ff1ff3ffdff800211f55000001febbf7ff9ff800311f0000017b9ef5bdcf78003000000f7bde57bdef000222f440000000f3356f799a800000000017bde77bdcf000222f51000000033ff3ffdfb800211f3000001ea9bf4ffd5b000117f = true := by
  decide +kernel

theorem seed21 : checkOwnerSeed 36 21 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s21c1).app ((Cheap.HC.of s21c2).app ((Cheap.HC.of s21c3).app ((Cheap.HC.of s21c4).app (Cheap.HC.of s21c5)))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,21),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s22c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,22),(2,35)] 0 0 23 0x52110000013dffe7bf900000314f515151151000000addbb76e980000312f44454000001feeff7ff9ffc00211f354000000ffff77ff9fffd0213f3352133000001bfdff7bb9eff7f314f5aa000001f7def6d6970000011f22000001e7fe77d29f0000011f000001f7def7d29f0000512f22000001ffdef2d697fc00011f222000001effe73d29fdfe0011f510000000006f1d68fff60011f000001ffdef3d29fff60512f12210000001fdef6d695ffa0010f000000001ef7d69dfde0010f0000001ffef6d69dfde0010f3000001f7fef3d61dffa0012f2221000000005ff6d697f7bf010f000000001ff7d69ff5ff010f000000007ff2d69ff5ff010f5000001fffef7d69ff7fe214f000001ebd7a7569d7af510000017efdf3d68fdfbf022f000001effff7d79fffff116f354000001f85fc2fc17f0bf10000007eb3f59d8cfd67221f540000007efff7ff97fdff211f300000002fcd7e69f35f92000000037f73fb9f9efe121f3331131131344000000000076ff9fdfe7013f30000000000b76e9dbb66112f330000012b6b569595af4a112f435000000fff9f7ffafff80214f323000000fffdf6ffaffff7214f33333000000ef7bd6f7adef7b112f10000003fff77ffb00000213f44251100000077ef73ffb5fe00213f455153400000058b062c583162020000003d7af5eb97af40322f3521440000007fdf73efb7f7df213f3230000007fff77dfb7ffdf213f334300000007ff77ffb77fdf213f33330000000000d7e6b735e92000000000036f9b7cfae121f30000002f6ad2d7b5696b112f44450000003fef77ffbbfe00213f440000003ffdf7ffbaffc0314f3540000003abbc5deaaf576300000034efa77d3be9de221f33540000003feff7fdbbffbf014f40000000093a01230024e00000003ffe57ff82fff9124f333333230000002b69c6f5b0e37a112f5445155000000077bd6e7bd0000212f00000017fff7ffbdffff116f4333333320000000f7bd6f7bcef7b112f333333333000000077bd6f7bd6f7b112f3300000002fff7ffbfbdff111f32000000017bd2f7bdcd7b200000001ef73deb79def022f000000017bd6f7b9cf7b200000000f7b5ef3bdef7022f1333000000000007fbbfdffe111f00000001ff73ffb9dfdc114f33333333000000007bd6f7bdef7b112f000000005ff7ffbff400211f34144000000007e77ff3ff780213f44000000007f37ffbff7d8213f341243000000007f71ffbdf7de213f34000000007ff77fbff5ff211f4000000007ff7bfbff5ff211f4000000007ff7efbff5ff211f3240000000077f7febff7df014f4000000007ff7ffaff5ff211f3544420000000077e7dfbf76fd212f44000000007f77ffbfd7df213f4000000007ff7ffbfe5ff211f41142000000000f73ffbdf6de213f3340000000001f7ffbff5df211f34000000000037ffbff5fb211f000000005a9426ad4613112f222230000000003f7ffbffdbf111f3000000000177ffbfffdf114f2000000000077ffbffff7115f333333000000000016f7bdef7b112f2332000000000007ffaffff6214f22220000000000051a3468d02000000000000f1a3c78e022f32000000000007ffbefdfe211f2000000000007ffbfddfe211f333000000000006f7a4cf7a112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s22c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,22),(2,35)] 0 23 31 0x344454000003fefef7bfbffde0211f23000003ff7fd7bfbfdffc113f3333333000001ef7ad6b7bd6f7b112f3444433354000003fefff7df3ffdff211f3333000001ee7bd6d73def7b112f44333000003fffd77efbffff0214f355334000003efdff6efbbf7fd113f333300000003dff7efbfb7ff113f333000001ef7b56e7bdaf7b112f455000003cffff7f7b80000313f445000003ffedf7f7bffe00214f3000003fffdf7f7bfffc0214f3000002850a142010a1420000001fbf7e5d7bf7efd222f3000003dc77f386bf71df00000037fbce7e79dfef3124f540000007feff7f7b7fbff113f3320000000ffdf7f7befff7214f33333000001cf69d4e7b4ee73112f4435000003ff7df7fbbff000214f55000002ffdf77fbbffc00213f33524000002ffff73fbbfffdf213f3000001cfdfb1bbb73f7e10000033dbfe7b3bcf6ff324f332000000ffff77fbafffdf213f3333330000016f5bd2b3aded5b112f34355000003bdfff7fdbec000314f53000003bf7ff7fdbef000314f453000003ee5f72f997dcb02000003d4fe27f53fa9f0121f324000003fffdf3fdbffff7214f35300000356f7e2dcbd5bdf0000003feadf7d5bffab7124f35124000003bfeff7fcbeffbf314f3543400000002ffb7fdbfadff111f33333000001ad7b52d4bdad6b112f344433333333000001ed7bd6f6bdef7b112f5000001bffff7ff000000314f35000003fcfff7ff3fc000311f5000003fe7ff7ff3ff000211f55000002ffef77ff3ffe00213f425134000002ffdf77ef3ff7d0213f3522344000002f7ff73ff3dffde213f33000003264c913224c9931000001fbf7e7de3f7efd222f140000007fff77ff37ffdf213f353300000001ffe7ff3fbbff111f3333000001ed6b52f635ad7b112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s22c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,22),(2,35)] 0 31 39 0x443000003f6ffb7ffbf0000211f44300000264c993260c99301000001fbf787dfbf7ef8222f33314000002ffff37fbbfffd8213f55351111142420000000c993264899320300000009122448912240100000018b122c58b1628232f33342000000003db7ffbffbf0214f3000001e77396f3b9cb78112f24235000002feffd7ffbbe000114f300000376add3b72ed8001000001fbb7c7dfbf7800222f333214000002efff53ffbbffdc213f354000003feffd7efbffdfc211f30000033b7fc76f3cedfc3000002fecfd7d93bfb3c124f52000001fffdd7ff9ffff4214f333333000001ce3bd2e71ded70112f32333000003fff5e7ffbfff00214f4214000003c5fe27f13f8bf01000003ee5f62fb97dcb0221f0000035b0da58696c3680000002feff277fbfbfd8223f3354000001baedc76ebb75da3000003ee5f627b97dcbe221f000003ff3667e68ffcd80000002bdfdc7b7baf7f6324f320000003ffde7ffbbfff6214f3333333000000ef730677b98f3a112f3435000003fcfff3ffbfc000211f55133000003ee7f73fbbfd000311f40000023468d1a3068d001000001fbf6e3dfbf7ee0222f3354000003fefff3bfbffdff211f3534000002ffff73febfffdf213f3333330000016d7ad2b6bd6f5b112f5000002fefff5ffa00000311f510000039ffdf5ffbc0000315f4444000002f7bde57b9ef00000000037b9ef5bdaf7800322f000003de97b5ef1bdc0010000037bdef5bdaf7800322f55000003dee735ef3b9e001000003bdef71deb7bc00022f000001d6b320eb19940000000037bd6f5bdaf7b00322f0000033bdc759dae7bc03000001ef7b14f7bd8f70222f2000003de7795ef3bdef41000001ef7bd4f7bdef78022f000001def7b0ef3bde771000003bdef71deb7bdef022f0000037bdef5adaf7bde3000003dcf7b5ee3bdef7022f31000003dc75a1ec3ad4f710000037bd6f5bdab7bde022f32000001dab7b5ed1bdef61000000f7bde57b9ef6bd022f000000ef6b9477a5cf3b20000007bdef5bdaf7ade022f0000002f7bd4b7b9ef5b20000001ef7b5ef3bdef7022f0000000d7bd066bded3300000001bdcf59dac7bce322f00000003d675bdab3bde0000000077bd4f7bd6f7b222f00000001ef71ceb7bde7000000003def5bdaf3bde322f000000017b54f7bd8f7b200000000f7b5cf3bdee7022f00000000f3246f398637100000000def5bdaf6bde322f44000000000f75ffbffedf214f340000000001f5ffbfffb7215f0000000000d4f5bdef6a2000000000071de37bdef022f4000000000075adad7bd63000000000034ef3bde77122f3000002c48751ed890ea3117f451000002bfff76ffb80000213f444433524400000215e4c29c9857932000003f7dd76dbafdf75124f354000003fefff6ff3ffdff211f340000003efff6ffbbfdff211f33333000001ae73d6d739ef6b112f45000003befff77fb80000311f455000002fdff777fbfc000213f5000003fe7ff77fbff000211f53000003bfeff77fbefe00314f354000003feff777fbffdf0211f3324000003fffdf75fbffff7214f334000003fffdf77ebffff7214f531440000003fbff777b6feff314f333333000001ad6b5656b5af6b112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s22c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,22),(2,35)] 0 39 51 0x551550000017bdef7bd800000312f34555000003fbeef7fd9f8000015f44000002f3bde37b9e800000000037bdef7b9af0000322f50000007afff7ffb78000211f000001dbfab7dbb78000117f000003bdfff7ffb80000314f5000003fdedf7ffbfc000214f32000002fdff77ffbfc000213f352000003bdfff7dfbec000314f50000007dfdf7ffb7c000214f3300000211c85509a400002000001ad6b52d7b58000122f433000003fefff7bfbfe000211f3000002681663340b200020000016e6bd6b7b5e000122f341000003ef7df7ffbe0000214f1000003ff75f7ffbff000214f5000003fe7fe7ffbff000211f3000001ab56a55ab560000000002fd7bf76f9fb000322f52112000003bd7df7b7bef000314f10000003f7df7ffbbf000214f000000600622300310002000000cf73c467b9e000122f344433335000003ffbdf7fdbff800214f33000001eb3bd6f5bde800112f3433222000003bfdfe7fbbefc00314f3000003364cd1b326cc000000001fbd7e79fbf7c00222f330000006006223003100020000014f5bc4a7bde400122f24435000003faeff7ffbf8000311f555515000002fd6bf7ef9fb000313f0000027bca773daf3a003000001ef6bd6f7bdee00022f5000001ef6186f7b9c20020000037bccf7bdaf7a00322f55000000eb6ad675b5ee0020000037bcef3bdaf7800022f000003bd0f33de87b8001000003dee7b5ef3bde00022f000001cf6bc6e7bdee002000002f7ade77b9ef600022f20000037a4ef6bd2f7a003000001ef6b46f7bda600022f0000033bccf71dae7a003000001cf6bd667bdee00222f1000003adef33d6b79c0000000037bcef79daf7a00322f552000003b1eb73d0b5b80010000036bc6f7b5ab7a00322f000002f5ade77a9ef60000000037bcef7b9af7a00322f31000001ef6386f6b9c2002000001b9ef72dcb7bc00022f55000003adef73d637b8001000002cee7b5673bde00022f0000003de763deb3b40010000007bcef7bda77a00322f0000000a4ef7bd2e7a00300000007ade77b9ef600022f4000000006ff7ffbff400211f0000000023d6f7b9ea002000000000ef7bdaf7a00322f30000011b68a61236f000117f4443354000003fef7f6ffbffd00211f4433000001ef73d6f7b9ef00112f55000003bf7bf7ffbef000314f454000003feebf7ffbffc00311f355000000effbf7ffabff80313f540000007efbf7ffb7fd80311f3300000210085508042a802000001ef4bd2f7a5ed00122f3444000003fff5f7ffbfef00310f43000000bf45f02f917e801000003fafdd5febff5c0321f3000003aefcf5d79ebbc03000003ffb577f6affec0124f0000003ffdf7ffbbffc0214f3333000001ef71d4f7b9ee40112f3244432000003fffcf6ffbfffe0214f2000003fffcf7dfbfffe0214f3333000001af7ad6d7bdef60112f244343354000002ffff67ffbfffd0213f3351200000215e442b89857902000001f7bf36f3a7def0124f50000003ffd77ffbbfff0214f3400000000ff77ffbfedf0211f4000000007f77ffbff7d0213f3000001e77346f3b9e770112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s22c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,22),(2,35)] 0 51 71 0x3114441000001fff7f7fb800000014f000001dffbe71b800000117f332000002feffe7ffa00000211f330000006186a2b08000002000000cf7bc467a00000122f50000027efff7ffa00000311f510000031ffdf7ffb00000315f115251520000036aff57fab00000011f50000037efff7fdb00000311f000002448751ed80000010000025b289775b00000227f33000003bffff5ffb80000314f00000213c85509a000002000001af3bc4f7980000122f000002def7b56f3800000000001cf7bd4f7bc0000222f00000387f3a5070c00002000003dd8f75ffb80000127f3512000003eeef77fbbe0000311f2000003eeffb7ffbe0000211f335110000002fdff7fbb60000314f00000123cc8099a600002000001ef6396f7b00000122f33300000133cc8099a600002000001c773d6e7b90000122f = true := by
  decide +kernel

theorem seed22 : checkOwnerSeed 36 22 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s22c1).app ((Cheap.HC.of s22c2).app ((Cheap.HC.of s22c3).app ((Cheap.HC.of s22c4).app (Cheap.HC.of s22c5)))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,22),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s23c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,23),(2,35)] 0 0 20 0x515130000006dfbf7e7560000313f0000006ffff7ff77ffff116f44350000003f7bf7ff7bf000214f332130000003dffe5ff7bfbff211f3230000003fbff7f77bfeff014f520000003ffbf7ff3bffef214f33330000000e77b5e73bdef3112f5415400000016bff5ff2d0000311f43333230000001fdff7fb7dff7f014f420000001ffef7ff79ffbf213f33233000000000013ff7dfffc113f00000016f7b5eb79def5112f2500000006fff7ff7b6000313f3333333300000006f7b5ef7b5ef7112f33333333300000002f7b5ef7b9ef7112f334400000001ff67ff7fdbf0211f34144100000001efd7bf7eddf8212f32300000001fbf6ff7fdfef214f334400000001ffe7ff7f9bff211f41144200000000efd7bf7ecdfb212f3430000000003f7ff7fdf6f214f300000000f714ef7b8e77112f400000000bff7ff7be800313f35400000000fbe7ff7feb80211f4400000000feb7ff7fefb8213f4400000000ffc7ff7febfc211f4400000000fee7ff7fefbe213f4400000000ffe5ff7febff211f2400000000fef6ff7fefbf213f2300000000fbf7df7fefef214f32200000000ffe7fb7febff211f2200000000ffe7fd7febff211f22000000003db79e5bcf6d000000000fab67d5f2eaf223f32200000000ffe7ff7debff211f352000000003ff7ff7fe7fe210f43000000000bf7ff7feeef214f440000000006f7ff7fef3f213f431330000000000d7bf7eedeb212f30000000000123468c1a12000000000005db376edd122f1000000000007ff7febfe211f00000000b384c959c664112f23000000003fe7ff7ffbff111f3333331113000000000fd7bf7efcfb212f30000000017b5ef7bdcf7112f3344000000000fe5ff7ffaff211f33330000000007b5ef7bdef7112f440000000003d7ff7fff6c214f21114430000000006f7bd6f7b5e012f440000000006f7ff7eff3f213f440000000006f7ff7ffd3f213f4000000000037fb7fff7b114f0000000007d7bf7efd7b113f33333330000000003b5ef7bdeb7112f30000000001f7ff7fffde110f24114000000000063df7efbf7211f4000000000077df7fffe7215f10000000000773d673b963000000000034ef73de77222f11000000000073df32fff7117f214114000000000015ef7bdef5012f000000000014ef7b5ef52000000000016f73def79022f41140000000000077d7febfd211f4151000000000007bf3ff9fd211f1414000000000007f77fbbfd211f000000000006795ef73d1000000000017bd6f7bdc322f4000000000017fe7ff7fd011f0000000000037b5cf5bd1000000000016f73def79022f44214000000000007f57fabfd011f000000000015ef7bc6f520000000000077b4ef7bd122f000000000015ef7b5eb520000000000077b5ee7bd022f0000000000057a5ef6b91000000000016f73def79022f114000000000007fd7febfc211f000000000014247de7b8117f214000000000007be7ff3fe211f2000000000005ff7efffe013f4000000000007ff7ffdbe213f214000000000007fb7fdbfa211f000000000007bf7efdfa113f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s23c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,23),(2,35)] 0 20 27 0x35000006effff7fb600000313f355000007eefff7fb7be000313f443324000007ffbff77b7ffffe210f352000001fffbf7fb5fffef214f33332000000003f77fb7fdbfe111f333000002deb7b56b5bdab7112f35110000079f7ff7ed7c0000314f55000007edfff7fd7bc000313f33513000003d43232844f50c82000007ef8fb5f17fbe38124f24000007fdffe7fd7ffbfe211f3355122000002ded1676837b45b10000057cfab67c5f3eaf223f33333000003dcf7a5ec7bd6f7112f445000007fefbf7fe7fe000214f000006b9b5c7ae7d700010000077ebbf7de3ef800321f22511523000003fadfd6fe37f400311f33254000005fffee7fe7fffbe213f3351132000001bffdf7fe1efff7314f52000000fffef7fe6fffbf213f33333000003de97a5ee4bd6f7112f5000002effff7ff200000313f34455000003eefff7ff3be000313f443322300000335f9a74d3e6bf32000000fce7e73f39f9cf321f3000003ff2b77e52ffcad0000003bcfdf7973ef3f7124f553000001fffef7fd3fffbf213f55511122000001468d123408d1a320000003870e1c3070e1c122f520000003ffbf7ff3bffef214f333323000002cab7b5651bdeb2112f4435000001fff9f7ff5fffc0214f3323000001fffef7ef5fffbf213f3420000000ffbf7ff5effef214f333000001def5b5ef5adef7112f34514000000fdf7e7ff6ffb00211f0000007cf8b67d4f3e802000000efe5f7f36bf9c0323f240000002bc8857920af202000000bebef7d76efae0324f33513000000fdffe6ff6ffbff211f23000000fffbf77f6fffef214f333333333000000def4b46f6a5e37112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s23c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,23),(2,35)] 0 27 33 0x34433135000007dafef6f73f8000311f5000007fefff6ff3fe000311f323000007fdfdf6ff7f7fc0113f3324000007fffbf67f7fffef214f3334000005fffef6fd7fffbf213f3333334000000000006ff7fffbe213f000002daf5b46d7adeb6112f33444333000007fefdf77f7fbfc0113f24000007fefef77f7fbfe0113f2534000005ffefb77f7bffd8111f24000007fdffe77f7ffbfe211f2244000001af8d746b635f1a1000004fd67e13f59facf221f33200000783dbc16d60f6f030000057cfab67d5f3eaf223f312000001d43272064f50c92000001bbef777d4eefbd124f3320000000ffef77f7effbf213f333333000003dab4a56d5a56f6112f433333000007ff7fb7bf7fdff8113f333333000003def7b5af7bdef7112f455000007defff7df3c0000311f351000007fdbfe7df7ff800211f4354000007fffbb7df7fffe8214f3522000003e9df46ca77d3be20000079cfce7c73f39f9321f532000001fdffe7df5ffbff211f340000007ffbf7df77ffef214f3333000003dea7b5cf53def7112f351000005bf7ff7ef400000314f355000007eefff7ef3e0000311f4513000007fdefe7ef7ffa00211f25533000006fdf3f7ef5fbf00312f3222514344000006bf7dd7ef3afdf4114f23000007fffbf3ef7fffef214f32233000000498244026093040000003bf5df2ef577ebb121f52000007fffbf7e77fffef214f320000007f7ff7ef77fdff114f33333333000001cee790e773cc73112f3451000005f7fef7f77f0000213f5000007fefff7f73fe000311f23000007bfbff7f77ef800314f3333552000005fffef7f37fffbf213f55222000001ffaff7f55ffebf114f0000001cb972e54b972e100000037efd7b77afdfb222f3333000003d6b7b5e35bdef5112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s23c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,23),(2,35)] 0 33 40 0x33000003efff77fb000000111f434314000007fddf67ff7ff800211f3234000007fdfd67ff7ffbc0211f33224000007fdff677f7ffbf0211f352000000fffb77ff6fffe0214f33140000000dff67ff7efbf0211f4400000001fe77ff7fdfb0213f344000000000367ff7ffbb0211f000002ded5356f6adeb0112f230000057fffb7ff400000113f44334354000005fffe37ff7fffb0213f2240000039f7f13ef6e7df83000005dfeb93fd777fa8124f3324000005fffeb6ff7fffb8213f54000007fffbb7df7fffe8214f33333333330000019ef314cf798e60112f333000007bbffd7fe780000111f34333000007fb7fd7fe7ff000111f000007dbeed7f67fb6001000007fcefc7ff3ff800321f4000007fffbd7ff7fff80214f3334000006c6ffd0df7b1bfc0000004fd7f978f73f5fc124f3000006fbf5d7763befd41000007befad7d75efbe8324f3100000244ff027f113fc83000001afd6d7eb2bf5b4223f540000007ffbd7ff77ffec214f3320000001ffbd7ff7dffec214f333330000038e6395c731dee0112f000003e7efc73f6a00002000005ebf7e7de3e0000123f000007efffe7ff7ffffe116f433000006ff7ff3ff400000111f330000077f7ff3ff500000111f3333153000007f47fe3ff1f0000311f35533000007fe3ff1ff4fe000111f35534000007def7f3df7f7b00115f4000007bdeb73de77b98010000077bdaf3bd6f7b80322f21000006f7bda37b5ed7800000007b5ed73da77bdc0122f2140000039a5531cd2adee02000007bdae73de573de0122f344000001c6f710e37b9a702000007bd6f53de37b9ec122f000006bdef715e77b9af1000003def7b1ef7bdef7022f000007bdec72de763def1000005ef7bd2f73def7b022f2140000073cad731e56bdcf10000057bdeb23d6f5b5e322f210000031ef3b18f79dec720000077bdef3bd6f79de022f20000067bde732d6f3b9e3000003def7b1ef7bd8f7222f3140000057bdeb2b56f5b5e3000007b9eb73d475bdee122f2000007bceb53dc75a9ef10000077bdef3bd6f7bde322f0000079def73ce77bde700000077bdef3bc6f7bde322f3220000003def729e67bd4f100000073def3b96f7bdc022f2000000199cf39c4c7bce30000001ef7b1ef79d8f7222f4400000000fef3ff7fefbf214f33414000000000f71da47b8ed1000000001ef38d6f7bc6022f000000000e73de573cef10000000007b1ef7bdef7022f0000000001c37b5ee7bd0000000000373de37b9af122f3000000000011e77bdef12000000000013bd6f7bdc322f000000000001e77bdef22000000000003bd6f7bde022f00000236f150246de2b8117f33331000007fd7fe5ff7ff000211f4000007fffbf5ff7fff80214f3311000007fdffe1ff7ffbff211f30000039f7f71ef2e7dfd30000036fcfe5f93dbf3f124f33341000000001fe5ff7ff9ff211f33000003de73b1ef39dcf7112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s23c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,23),(2,35)] 0 40 47 0x4431000005f7bef7ff7f0000213f51000007f9bfe7ff7f8000211f11000007fcbfe7ff7fe000211f30000067cb9b3e74f98003000003f7af97bf7ef800222f2000007fdbfe7ff7ff800211f4435000005ffbef7fb7ff800213f000006ddbb76ed5bb0003000003f7afd7bd7ef800222f33441111111144000000002b56ad5ab000312f000003d2b7a5e97bd000112f331130000057bdef7bd400000312f1000007bfdbf7ff780000315f4000003ced7b5e77a0000200000763def7b96e0000122f55000007ebdff7ff7b8000314f455000007fe5ff7ff3ff000311f55000007bf9ff7ff7ef800315f0000076bc6f7b56b78001000007bdcf73de77bc00022f4000003ce9235e759980020000077bdef7bd6f7800022f220000075bdab7ad6d78003000003ded7b5ef7bdc00022f000004b79de65b5ef40000000077bdee7bd6f7800322f22000007ff5ff3ff5ffc00011f2000007bcc563de72b00000000077bdef79d6f7800322f000006f79de37b5ef40000000077bdef7b96f7800322f4000001ced7b5e75bdc00200000173def7b94f7800122f510000005bdaf7ad65780030000005e57b56f33dc00222f0000003bdef7bd6b780030000001ed7b5ef7bdc00022f10000000bdef5b56e780010000000ed7b56f7adc00222f1120000000693b5ef595c00200000003daf7ad6d7800322f00000002dee7bd6f3000100000001cf53de77ac00022f44111400000000d7b5ef7bdc00012f000005890ea3db121c00117f3000003ffeff7f7000000113f33433343000003dee7b5ef7bde00112f2431000007edf7e7ff7e0000211f35000007b7f7f7ff7e0000314f343345000007fff3f7f77fff00214f32000007bff7f7fb7eff00314f000000297743ba59d20010000003ed7f6ff33fd00321f333000003c6f5b5e37ade00112f2330000057ffbf7df400000111f3442351115444000007bce9e7ef3f7800311f333000000ffc3f63f71ff800000007f6fbb6fd3fed80321f340000006e7bf5cf77b98010000003dfbe7bf74f780324f3333000001dce3b4ee73de00112f433000002fffdf7fe600000113f333214000007fdfd67ff7ffbc0211f33224000007fdfde77f7ffbc0211f000007a1fd07e87f43c00000005feedf76f3bfdc0321f440000003ff9f7ff7affc0314f3333000002def5356f7b9e80112f4355000007fefef7df5fe000114f333000007df7ef7f77fb000111f324000007bffe77ff7effe0314f3335000003fffaf7ff3fffe0214f3333000003de7635ef3b9ee0112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s23c6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,23),(2,35)] 0 47 56 0x35111110000035ef7b5ef700000212f0000072dca73d660000000000035cf7b5ef700000222f50000076ffff7df700000314f40000071dfff7df300000117f31000005bffbf7ff400000214f4325000007be7ff7ff380000311f2000007bff7f7fe780000014f4331000007bffbf6ff780000214f4440000019e73b4cf380000112f30000079ffff7ff780000314f51000007cdffe7ff7c0000211f442000007dff7f7fe7c0000014f3350000079ffff7df7c0000314f351000007ddffe7f77c0000211f440000038e77b5c7380000112f44331000007ef7bf7ff7e0000214f3322125000007aefdf3ef3e0000311f4435000003eefff7ff3e0000311f30000038e77b1cf3a0000112f43111000001f7efd7bf400000212f55000007d6fff7ff3c0000311f342000007f7f7f7fe7f0000014f34421000007f5ffe6ff7f0000211f343000001d6e794ef730000112f331000007f3bff7ff7f0000210f432215000007f8fde7ff3f8000311f43330000074a5fe14b7d00001000007bbf5f7fa3e8000324f43500000003fef7ff7f0000213f000003d2f4b5eb7a0000112f350000076dfff7ff700000313f41000007f9ffe7ff7f8000211f5000007fcfff7ff3fc000311f3425000005fdffb7ff77c000014f325000007fcfff7bf3fc000311f41000007fdfbf7fd7fc000214f3400000358f5b5ad7ac000112f33115000007fcefe7ff3fe000311f4322152000003fedff4ff37e000311f3444000003dee7b5ef73c000112f331111535000006bd7af5eb400000112f510000077d7fe7ff700000211f3433155000007ae7ff5ff7ea000314f000007ff3ff7ff7ff000210f30000073578a7cd7e60002000005de6ef7773bb000021f422000007fe7ff5ff3ff000311f52000007fb7ff77f7fe000014f000006ee7f773f3bb0003000007df5fe7af77d000023f341000001ff7ef7ff5ff000213f3330000025636b52b5b5000112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s23c7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,23),(2,35)] 0 56 71 0x32000003ebfff7ff000000313f11115000003fcfbf67d000000013f21000003fdbfe7ff000000211f3212000003eeff77fb000000011f44334000003dab725ed000000112f44334322000005fdfee7ff400000211f21000005fdff67ff400000211f44411000005fdffe7bf400000211f5000005bffff7ef400000314f0000015ee634af400000112f4550000067efff7ff200000311f31000006e5b5c772400000100000673de773d600000322f000006f6bdc37b4000001000002def7b5ef600000022f1125000006fff1f7fe200000015f222000006fdfbf7ef400000013f22000006bffdf7ef600000011f221252000006dfbf747d600000013f22000006fbffd7fe600000011f4000004ef7bd6f720000000000067bdef6bd600000322f4221120000067bdef7bd600000012f55000006fefff7ef200000311f45000006effff7fd600000314f55000006fefff7fe200000311f00000236f15424600000117f = true := by
  decide +kernel

theorem seed23 : checkOwnerSeed 36 23 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s23c1).app ((Cheap.HC.of s23c2).app ((Cheap.HC.of s23c3).app ((Cheap.HC.of s23c4).app ((Cheap.HC.of s23c5).app ((Cheap.HC.of s23c6).app (Cheap.HC.of s23c7)))))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,23),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s24c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,24),(2,35)] 0 0 22 0x15b9ee7bccc000030000009def735ed40000222f000001dffff7fedfffff116f000000def7b5ee68000000000005bdef7bcec0000122f00000073deb7bcef00003000000b5ef73dee70000222f0000007398e738ce73801000000ef7bd6f6adef00022f3000000f7bde77acef7bc00000007bdee7bcef7bde122f000000439ab1a0cd5ad03000000bdef73dee7bdef022f100000035ef73dae7bded20000007bdef7bce77bde122f0000000f7bd6f6adef7b00000001def73dee5bdef222f1322000000d7f9e3fce5fe7a114f4510000005bffd7fef40000211f343335220000007bffd7eef7f7ff211f33333000000000057fef7f7f7211f0000001def73cef7bde7112f50000002dfff7fefbc000313f4352414440000002fdfa77ef9fbf6212f33333330000003def63def3b5ef112f4430000001d57e2be55fa0010000001ef5f7eebd7d00321f332240000001bffd7befdf7ff211f3541230000001fddf7ee7df77f213f3420000001ffdf7fef9ff7f213f33440000000001d7fefdf7df211f20000001ce7739e71bdcf112f335440000000bff57fefef7f0211f33334314000000000ff5f6fef9ff113f30000000def73def6bdef112f21300000003fdf7feffbf7f114f4000000017fd7feffd000211f5415000000019fb77efdd800213f100000001dff7faffdc00014f4400000001f7d7feffd700211f4400000001fbd7feffd780211f3100000000c6118c6318c41000000017bd6f6bdcf78022f400000001ffe7fefddffe014f00000000b5a52a5ad6b5100000001def7bcef5bde022f1111115200000001f7f7fef7dfdf214f10000000031846218c6311000000006f73def795ef222f44000000001fd7feffd5ff211f14000000000392b2bdcd5900000000007b5ee7bde77122f444414000000000073def79def212f44341443000000000073d6f79de3212f100000001118788c7c463114f4400000000fbd7feffe780211f34300000000f7e7feffefde214f100000000d6d720636b90300000000ed73def6adef222f13200000000f9e7fcf7ee7b114f40000000077d7fefff700211f34000000007fd7fafff7ff211f4000000001fd7fefff5ff211f30000000075f7fafff57f114f3440000000037d7fefff300211f333342000000003fd7fefbf3ff211f333000000002773def3b9ef112f3144000000001fd7befff5ff211f144000000001fd7feffd5ff211f344441000000000073def7bdef212f000000001db7bedfdd6f114f33132000000000dd7feeffe77114f230000000003f7feffff9f115f22100000000005638e863143000000000073cef7b5e7222f3000000000077eefff777114f14000000000027fe7ffbfa011f000000000032def7bdeb2000000000016f6bdef7b022f00000000000778dee7b800000000000335ef7bdeb222f1144000000000017f6fff7fb211f1122000000000017fef7f7fb211f111000000000014a42942521000000000033ded7b5eb222f44000000000017fefff3fb211f1000000000037febffdfb011f000000000033def7bd6b2000000000016f6bdef7b022f000000000037feffffdb214f00000000002642b7215b114f000000000017fefffffd110f333333000000000003def7bdee112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s24c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,24),(2,35)] 0 22 30 0x4433500000ffef7f7deffe000214f42555300000efefbd7defbfb80114f332400000ffff7f6deffffdf214f53000007fff7f7de7fffdf214f333333000005bceb72de75bd6f112f351100000db7fff6eec00000314f445100000ff9ffd7eeffc000211f5100000ffb7fd7eefff000211f33553300000637b1b18cec6f63100000fb97dc3ee5f72fb221f4443112000000001f366cf9f3e73000000003e74e8f3e7cf021f00000ffbffd6eefff7ff211f22300000ffbffd76efff7ff211f3544000003fbffd7eebff7ff211f33351320000000006f7eedffd7b114f33000004bd6f724eb7bd2f112f345100000beffdf7f6fe0000213f521111553300000e7cf9f3e6cf8000312f2213300000f9f7ff3f6fe7000314f43333200000073f9867631cfe600000039fb5f3f6be7ed7324f531220000007ebff7d6f7faff114f3333000007ad6f73d6b7bdeb112f35100000dbfffb7fac00000314f35100000febffd7fafe0000211f500000ff77ff7faff0000210f4332253400000beffdd7fafbff7c213f2300000ffff7e7faffffde214f321400000f29f946ca7e53f21000009facfd67ab3f59f221f351400000ffbffd7f2fff7ff211f33333440000000007d67ab3f51f2000000000747fa7fd37e121f333000005a5ef42d2f7a569112f43432213300000fb7fbf6fcfedf80314f3000008d73b12e4635cec00000077fe6c7fcddff98124f33333333000007bdeb53dcf5adef112f100000653dcf7386c000030000079ded73de740000222f000007dffff7fe7fffff116f344435000003fff5f7febfffc0214f3000002fbfcd37e9beff31000003af77f1eebebddf324f355223000003bfdff7f2beff7f314f52000001fff7f7fe9fffdf214f333333000003adad73d696bdeb112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s24c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,24),(2,35)] 0 30 38 0x33244433500000feffbd7fefbff80313f3335400000f3eb7c7d6fcfadc3000006fff2d7f65bffc8124f3140000073eb9d5ccae7d703000009facfd67cb3f59c221f000000d1a3468c1a34681000001efdf977eddfbf4222f3340000001bffd7fefdf7fc211f3333000007a9ab53d4d5bde8112f222222100000ef7bde37adef7bc1000007bdef63def7bdee022f100000e739ce738ce739c1000007bdeb63daf5bdee222f3333000000001ce738ce719c1000000000b63def5bdee222f33300000bc7b5e3daf1ed78114f43444343224000001ff0fd07ec3fe1c100000ff47f83fc1fe8fc321f33200000ffff7f3f6ffffdf214f32000001fffdf3fedfff7f213f3340000003ffdf3fefbff7f213f33333000007ada753d6d3adeb112f3311300000dbf7ef5fac00000112f5100000fbbffd5fef80000211f400000b972e54b872e4001000007efcfb57efdfa00222f3000001830604183060c0100000162c581162c58b0200000e1c3850e0c3870c332f32400000fff7ff4fefffffd210f3333333000005bdef50def7ad6f112f31000003ffdff6fe000000111f4113500000fdfbf76fcf80000112f3100000ff9ffd6feffc000211f432224400000bfdfdf2feff7f7f213f33332200000bfdfdf6eeff7f7f213f3333330000079def72cef7b9e7112f31100000bfbffd77e800000211f44100000ffbffd77eff8000211f33333400000d3dffa53ef4f7fe3000007bbbef576deeefb124f33200000ffff7f76effffdf214f33200000ffbffd77cfff7ff211f33333310000000000077efff7fe211f00000399ef714cf7bce6112f55000006fff7f7be000000111f2500000efff7f7bee00000214f000007bdef739ef00000000000f3bdef7bce80000122f55000007ad6f739eb60000200000def7bd6b6bc0000022f12000005bdaf729ed7bd60000000f7bde77bcef7bd0122f00000def7bd6b6bdef78000000f7bded7bcef7bdc122f000007bdef739cf7bdef200000f7bdef7bcef7bde022f000001ef7bd6b6bdef7b00000037bdef7bcaf7bde122f10000001ed7b5ae6bdef700000003d6f739eb3bdef222f32333000002aff957bcabfe55114f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s24c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,24),(2,35)] 0 38 47 0x300000bfebff7fe800000311f0000071daf73cef00000200000e77b4e77ad00000122f45500000fcfbff7fef80000314f515000002a1a77154f30000200000f719ef7bccf0000322f400000bdeb7b5ee7bc000000000f7a9ef7bcef6000322f00000f6b16f7b4eb7000300000ed72de76ad6f000122f5500000ffe9ff7febff800311f00000f7a1cf7bc2f7800300000ef7b5e77adaf000022f00000f7a1e77bc2f78003000007bdaf73def7b800022f00000def3bd6f6bde800000000f7b9ed7bcef7800322f000007bdaf03def78800200000ef7bde77adef000022f000007bda7739ef3b800200000f7b9ef7bcef7800022f31000006f7bda372ded000100000e7b9e7734ef3800322f45000003febff7febff800311f55551540000007b9ef7bcef7800012f40000000f3356f6b9a80000000001b9ef7bced7800322f55000000052f339ab69800200000007b5e77adaf000022f00000007b5e67ada70001000000039ef7bcef7800322f5500000002bff7febfb800311f00000b121d47b6243800117f2233500000bbfdff6fef00000111f42400000fbfcff7fefefc00314f3225400000bffddb7eefff400213f421400000ffbdfd5fefff400211f34333000003bdcf31dee79c00112f23100000fbbefd7fef80000211f444334333000007bd6f73deb7bc00112f33313500000ddbf7e7debc0000112f33315500000dbef7b7fef6e000314f322400000ffbf7d3fefff700211f55200000ffef7f7eebffd00311f33142000005bff7b7fe76ff00314f3330000044812222409110020000039ce771ce73bc00122f222223200000d79da76bcef7b003000006bdeb735ef7bd80222f000007bde953def6bd80200000def7bd6f6bdef00022f00000ce739c6709ce700100000f7bdaf7bcef7b80022f000001ef7ac6f6bd67000000002bdeb735eb7bd80222f000000bde973dee6bd8020000007bdaf7bcef7b80022f00000023daf7b0eb7b8030000003deb72def3bd00222f310000000002f7b4eb7b003000000000373d6f7bd00222f000002aff957fcabfe00114f4334333333000007bded73def7bdc0112f23300000cfffef7fe600000113f233500000fefbef7fefbf800313f432251440000050a142050a142800000006eddab76eddbb60322f322400000ffbfed77efff7e0211f354000001bffef7fedeffe0314f3333333000006bdae335ed719a0112f244513500000fef7f73fade0000111f3343300000d86d6436a61b5b0000000bffed77e6fffb70223f5400000f9fb573f6be7ed0300000bf73f76e6efdcf0124f00000051a3468c12346010000006fdf377ef5fbf0222f33330000078deb73c6f5bde0112f3433513400000dfb7fb77ef7e000114f4322314440000054a950254a952a01000006ad5a956ad5ab50322f330000039fb5b3f6be7ed03000001f9dfb73ab7e778124f333144400000001dfb77efddbf0212f333000007bd6f13deb78de8112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s24c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,24),(2,35)] 0 47 57 0x4343343000006bdef73dee00000112f33325500000f7bfbd7def00000011f3300000103c08080e0000020000073d2f53de900000122f32451111500000d3cebf75eb80000311f5100000fbaffd7fef80000211f2222500000fbc7fe7fe380000311f4342100000fbbffc7fef80000211f3451000007bbffd7fe780000211f5000003befff7feb80000311f4000007bc6f43de300000112f3100000bdff7f7fe800000214f43500000fdefff7febc0000311f251500000fdaefd7febc0000311f22111000007cfd7b77efc0000212f42221000007cfdfb77efc0000012f32100000fdbffd5fefc0000211f455000007defff7fe3c0000311f340000039ce731de700000112f23000005adef73dec00000200000def7bd6f6800000122f5100000febf7d7fefe0000211f11115100000fe7ffb7fcfe0000011f000004e739c6721c00001000007adef73de760000222f3000001eff0f7f87a0000114f435500000fe5fff7fefb0000313f21500000fb77ff6fefe0000314f400000e953a74e8d300000000007e7dbb77efd0000222f34100000ff7f7f7deff0000214f515000003b7fff6febe0000314f43000007b56b73deb50000112f1000007fbffd7fe000000111f4332500000ffafef7febf8000311f43433000007b9ee73def70000112f332100000ff9ffd3feffc000211f4000004481222240900002000003bdef71def78000122f100000956f6b4ea700000100000f7adae7bce00000022f00000d72deb6bcef00003000007b4ef73def70000222f4400000f76fff7feede000117f400000e5d3b76ecd00000300000d3b76e5dab00000122f35311500000fa777f5fefe0000314f441400000fee7ff7fefbe000313f33443500000bff7df7befff000213f33200000bff7ff7faffe000310f43112000003df7ff7be7fe000310f33000007306f639877b000112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s24c6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,24),(2,35)] 0 57 71 0x3111550000077bdef7bc000000012f11155000007bdef73de000000012f00000373dee5bc000000300000795ef73ce000000222f111100000337fd93fe000000114f43100000bdff7f7fe800000214f44212000009feeff77e800000011f32211000003efdfb77e800000012f451111125200000af5ebd5ae000000312f3100000bfff7f7ee800000214f0000039dcf31ce800000112f000004bde7625e00000020000057bdef7bc000000322f51500000cfdfbf7eec00000013f3400000de17bd6f08000001000005bded73dec00000022f1200000dbff7f7fec00000315f4441000005bdae71dec000002000009def5b5ee400000022f000005bdae72dec00000200000def7bd6f6800000022f00000def6b9676800000100000cf795e77ac00000022f551100000cfdfbf7cec00000313f000009def7b5ee400000000000d7bdef7acc00000322f5500000dfefff7fa800000311f551500000cfdfbf7ecc00000313f0000046de2b048c00000117f = true := by
  decide +kernel

theorem seed24 : checkOwnerSeed 36 24 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s24c1).app ((Cheap.HC.of s24c2).app ((Cheap.HC.of s24c3).app ((Cheap.HC.of s24c4).app ((Cheap.HC.of s24c5).app (Cheap.HC.of s24c6))))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,24),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R2.H3 := by
  intro i hi h
  interval_cases i
  · exact A325480Modular.seed18
  · exact A325480Modular.seed19
  · exact A325480Modular.seed20
  · exact A325480Modular.seed21
  · exact A325480Modular.seed22
  · exact A325480Modular.seed23
  · exact A325480Modular.seed24
