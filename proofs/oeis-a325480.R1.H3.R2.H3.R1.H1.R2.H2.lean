import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R2

-- Step oeis-a325480.R1.H3.R2.H3.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a325480.R1.H3.R2.H3.R1.H1.R2
-- Credit: @edjez
-- H2 := ∀ i < 18, 11 ≤ i → A325480Modular.checkOwnerSeed 36 i = true
-- The certificate checkers and their soundness proofs (namespaces Cert, Fast, Free, Cheap) are copied
-- from @adammcarter: Cert from the merged proofs/oeis-a325480.R1.H3.R2.H1.lean (PR 225442), and
-- Fast, Free and Cheap from PR 227235 (proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/225442
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227235
-- The certificates below were generated for width-36 seeds 11 to 17 (fail-first prime order, class kills).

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
theorem s11c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,11),(2,35)] 0 0 15 0x1000000003ff7ffbfb000311f33322121000000007fe5bbfcb7ff114f000000005ef72e7f97bf1000000007df2fefd377e023f2000000007ff7bf7fb7ff214f3333000000003de77a5eb7bd112f110000000067a46f3bd20010000000029e73bdcd600222f0000000072b5ef79560010000000035e77bded700222f30000000057a5e76bd6f21000000003de77bded7bc222f10000000039e73bdcd79d2000000005ef7bcef53de022f000000003de779ded7bd2000000005ef7bdef53de022f22000000007735aa5b96d51000000003de77bded7bd022f000000003de77bced7bd2000000005ef7bdef53de022f000000004f128ee785470000000003de77bd6d7bd222f0000000076b5cf7a56e71000000003de77bded7bd222f000000003de77bdec7bd2000000007bd6f7bdc77b022f0000000000f6bdef535e00000000001e77bded79d222f0000000063e7bdc6c7df117f1000000003ff7ffbfe000311f31000000007f77bfffe7f0214f31000000007ff5bfffe7ff214f3220000000024f7927bc13d30000000073e7f9f7e4fb023f3331000000007fd7feffa7ff211f1000000000ff7bfffe6ff214f33000000003d657bdea6bd112f0000000025e75bdaf2002000000000ef7bdef7200322f31000000002f73caf7b1e00000000003d677bdef3b0222f0000000035e71bdaf3ad2000000001ef7bdef73de022f2000000002f63def7b1ef0000000003de75bdef3bd222f000000003b96f43dc37a0000000003de773def3bd222f2000000001ee3bdcf71de3000000003de77bdef3bd022f000000001ef73daf539e10000000037b5ef7bd2f7022f12000000000eb1b9ef50dc1000000000de77bdef2bd222f000000002b7797dfd2ff117f43511111111540000000018f3e7cf9520312f31000000001ff6effff5ff213f3000000001ff7effff5ff213f51424000000001bf7f3f7f5e7010f321000000001fd7fedff5ff211f22000000001f77ffeff5fd014f1000000001f377fe6e5fc3000000000bf7ed76f5af124f3000000001cf7bf9e75f33000000000ff769ff653f124f511114000000000460d1a3440d20000000002952a54a152122f333000000000000d1a3448d20000000000173e7cf1f1122f000000000ce663c67531112f431110000000005a4ef2ad6761000000000de77a9ef6bc022f0000000006f7b5e372da0000000000de779def6bd222f22000000000ff5ffeff67f011f0000000002f7a5e172d23000000000de77bd6f6bd222f20000000007a5ef3ad6f71000000000de77bdef6bd022f000000000d657bdea6bd2000000000bd6f7bde27b022f0000000001657bdeb69d20000000000f7bdef72de022f0000000003e7fde6e6df117f333320000000007f7bdfff77f214f20000000007f7bfbff77f214f220000000007d7fedff77f211f3333111000000000005fdefe77e111f0000000005e7799ef73c112f4414140000000000e77bdef7a0212f0000000002f7fffff7bf116f3310000000001f7cffff7df213f332422000000000176fdfbf7cf012f33330000000001e75bdaf78d112f30000000000f3fffff7ef110f23000000000033fffff7fb110f000000000016f7b1277900000000000067bdef7bd222f000000000017bdeb73dc000000000000779def7bd222f1000000000013def7b1ed00000000000077bdef7ad222f000000000016fdfbf7ed113f1110000000000077efbf7de211f000000000007bffff7fe215f21122000000000007bdef73de012f221220000000000077bdef7bc012f22000000000005ffeff77e011f20000000000077996f7bc2000000000007bde373de122f114122000000000007dfbf76fc013f2000000000007fbffd7fe011f2000000000007fdffe7fe011f1000000000007effff7de214f0000000000073dc247de117f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s11c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,11),(2,35)] 0 15 24 0x35313150000000039e77b5ef780212f3000000007ef7bf7ff7e0215f0000000077b1ef7bd2f71000000006f73de77b5ef022f000000005ef5bd6f73de30000000077b5ef7bd6f7022f000000007b96b73dc75b0000000003de67b5ef7bd222f13000000001ff7bf7ff5ff215f333000000007af0ef7ff5f1117f313000000007be7ff3df780014f123000000007fb7ffbff5f8111f313000000007df3bfbff7f7114f3000000007ff5ffbff5ff111f3000000007ff7bfbff5ff111f3000000007ff7fdbff5ff111f1113000000007fe7ffbdf7ff014f3000000007ff7ffbef5ff111f3000000007ff7ffbfd5ff111f2222000000000016f7bde77910000000000077b9ef7bd022f1000000000007ffb7f7fe014f000000007a31bd18d68c014f3315000000006bf7efdfb600312f43231133000000003f71ffcff670111f33000000007fe3ffdff6fe111f23000000007ef5ffdff7fb114f3000000007a17d0de87f40000000003ff1dfcff67f121f2000000005ff7efdff7ff213f30000000064c1930644990000000005bb76ed5b376122f000000004fb67dd3e79f0000000007ef3f7dbb6fd121f3534133000000003ff1ffcfb67f111f33000000000ef7ffdff6fb114f33320000000025654bd2b6a5112f3333000000007f97ffeff7f0113f32133000000003460d1a3468d20000000079f3e7cf973e122f323000000005ff7fbeff77f014f000000006ad5ab46a55a0000000003f76fdcbf7ef222f333000000007fd7ffefd7f7113f53133000000001460d1a3448d20000000019f3e7cf953e122f33000000003da37bced5bd112f43000000003d677bd6f7b02000000006f73def7b1e0122f000000006f731677b1cb1000000003de77bd6f7bd222f000000005ed59de762de3000000006f735ef7b5af022f000000007354f7b1a27b0000000003de773d6f7bd222f22000000003ce679d6773d20000000046f7b5e373da022f12000000002f735c87b5ae1000000005ef7bde773de322f000000006f53def3a5ef10000000077b5ef73d6f7022f000000006b73def535ef1000000003de77bd677bd222f313000000000fb7fff6f6fe115f3000000003b7755e376fe117f000000003dc77bdae0002000000001ef7bdeb7000322f4510000000031e73bd8f70020000000037b4ef5bd200122f3000000002dc77bd2e7bc00000000077a5ef7bd6f6122f000000001ef73ccb73de30000000077956f7bc6b7122f0000000037b5af5bd6f71000000005ef7bdeb73de022f220000000075b5ef5ad6f71000000003de77bdaf7bd222f0000000039e73bd8f79d20000000077b4ef7ad677122f3000000003dc77bda63bd2000000005ef7bdeb73de322f3000000005eb6bdeb535e30000000075b5ef7ad6f7022f220000000037b4ef5bc2771000000007ad6f7b9677b022f30000000001f7fffbf7dd114f20000000023e73fda47de117f31000000005ff7fff9f400313f31000000007ef7bffdf7e0214f3000000003bc74779e0ec00000000057c7bafdf75c124f31000000007fc7fefdf7fe211f1000000007ff6bffdf7ff214f322000000007fe7f7fcf7ff314f330000000073f3f9edf4fe1000000006f97f7cdf3e7023f31000000007ff7bffd77ff214f553111220000000057e7bafde75f114f3330000000037f7bffdf3ef111f10000000007f7effdf77f213f332000000001cc673cc6339112f2331314000000003ce77bdef7a0212f000000007ef7fffef7ff116f51115000000005ef7bdef7000012f30000000077b5ef7b56f00000000005eb7bdef73d8322f2000000005ee7b9ef73de1000000003de77bde77bd022f2000000007fd7feff77ff011f1000000005e97bdef03de1000000006f73def735ef022f0000000005e77bde773d20000000006f7bdef735e322f3000000005bb7fabf376f117f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s11c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,11),(2,35)] 0 24 34 0x3000000003ff5ffeff000111f33000000002ff5ffeff600111f5110000000056f5bd2f730030000000057b4ef6bd600122f3121000000005e61bdef71d03000000007731ef7bd0f0122f210000000014e57bca77bc00000000077a5cd7bd6e6122f000000002de47bd6f73d00000000077b5677bd2f3122f1000000003d453bdea2bd2000000005ef59def73ce022f000000006f71daf7b5ed0000000005ef59def73de322f120000000077a4e53bd6761000000005cf595ee73ce322f3000000003de5781ef7bc2000000005ef5bdef73de022f0000000056f5b5cb73da3000000003de57bdef7bd022f120000000073b5ed69d6f61000000005ef4bdef735e022f12000000003de57816f7bc20000000076b5ee7356f7122f0000000039e53bd8f79d20000000077b5ef7bd6f7022f000000005af5adec73d63000000003de573def6b9022f1000000007725ee7b12f71000000005ef5bdef73de322f000000005ef5bdef53de30000000037b5ef5bd6f7022f120000000057b4ef6bc6771000000007bd4b7bde75b022f000000000ee1bdef70de30000000007b5ef7bd6f7022f210000000001b5cd7bd6c610000000000f5bded73de022f300000000236515c246de117f000000002ce67bde76002000000006bd6f5bde600122f0000000056f6bdef730030000000035e67bdef700222f352000000006f72caf7b5e00000000006b56f7b5e770122f000000005ec4bdef62de3000000003de67bdef7bc222f000000007bd4b7bde67b1000000005ef6bdef73de022f2000000003dc65bdee3bd2000000006f62def7b5ef022f2000000005eb6b52f535e3000000003dc673dee3bd222f2000000005ee2bdcf71de3000000003de67bdef7bd022f000000007bd6f73ce77b1000000003de67bdef7bd022f000000007bd2f5bdc57a10000000077b4ef7bd6f7022f000000003de67bdee7bd2000000007bd6f7bde77b022f110000000007946f5bc6b70000000000bd6f5b5e67a122f0000000001d0d3bce44910000000000f6bdef73de022f00000000636697dec6df117f3331000000007f577efff7f0211f3000000007fb77fffe7f8114f0000000071e70fbc75e23000000006ea775fba7dc121f331114000000003f727dfbf7ef212f31000000007fd57efff7ff211f22000000005ff77bfff77f014f2000000007ff73efff7ff214f2000000007ff73f7ff7ff214f21000000007fd77edff7ff211f33112000000007ef77fdeb7fb314f3114000000007df77fbed7f7314f0000000016f57edeb5db3000000001fc37ff965ff124f31000000000fd77efff6ff211f33000000003d217a5e94bd112f4000000007df7bffff7c0114f21310000000077e7bbffd5fe113f33220000000077f7befff7df014f22000000007bf7bf7ff7ef014f331000000007fd7befef7ff211f33000000003de73a5ef7bd112f43000000005e559d2f62d03000000006f335ef795a0022f000000003de71bdef7bd2000000005ef79def73de022f12000000003ce653de773d2000000006f72c6f7b567122f000000005eb69def534e0000000003de759def7bd222f000000006753ded3a5ef1000000003de75bdef7bd222f000000003de75bcef7bd2000000005ef79def73de022f000000006b739ef5b5cf1000000003de75bd6f7bd222f000000006f33d6f795eb1000000003de75bded7bd222f31000000000ed59d2f62de3000000000ce65bde763d222f000000006b7795c7d6ff117f323000000005df7effff7c0113f3000000005ef7effff7e0113f3000000005fd7effff7fc213f3000000005fe7effff7fe113f33000000007fd6eefff7ff211f3000000005ff76ffff7ff113f31000000007fd7e6fff7ff211f3321000000007fd7eeeff7ff211f3000000005ff7effef7ff113f3000000005ff7efff77ff113f31000000007fd7eeffe7ff211f3000000001ff7effff3ff113f330000000007d7eefff77f211f333000000001cc663ce6339112f000000001de773def4002000000005ef7b5ef7000022f33000000007af7f7ffb780111f231000000003cc673de773c2000000005b96f7adc778122f000000003cc2719e633c2000000006f73d677b5ef022f000000007bd4f7bde77b10000000077b5e77bd6f7022f1000000007b96f3bdc77b1000000003de773def7bd022f1000000006bc6f7b5e77b0000000005ef7b5ed73de322f000000007ad6e7bd27731000000006f73d6f7b5ef022f000000001e77b56f33de0000000003bd6e7bde373122f1000000000396f7adc73b10000000001e773dcf7bd022f000000000063b5ef71d63000000000056f73de773122f000000000023b5ef71da3000000000016f7bde77b122f0000000059d1e2fdb3b3117f33000000007e77fbffd7e0111f000000007ef7fbfff7ff116f33000000007eb7fdffe7e0111f000000007ef7fdfff7ff116f433000000007fd77efff7ff111f3000000007fd7fefbf7ff111f3000000003ce67ade773d2000000005ef7bcef73de322f331113000000000007bcef73de012f000000003bf77efb77fe117f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s11c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,11),(2,35)] 0 34 42 0x441000000007d77fffef7c0314f211115000000005de7bbbef740114f2000000007df5ffffb7c0014f35000000007df7dffff3c0014f320000000075f7fefff7c0014f20000000079f7ff7ff7c0014f321000000005df7effbf7c0213f31000000007df7fffeb7c0314f1111115000000000d77ebbf54c0311f30000000035655a5ab680112f4431115000000007ee7f7bfb5e0311f1000000007ef77fffe7e0014f21000000005ef7cffff7e0213f3321000000005ef7effbf7e0213f330000000034e75bdaf7a0112f343111000000003c165e0f27000000000007e23bf71d7b0323f2211111000000001425ca56e5200000000004345e1eaf0f0323f111122000000007f727feec7f0314f32000000007f77effff5f0014f32112000000007777beeff7d0014f000000003e15f46fa7702000000007b67df3ef1f0021f3000000006f257df5a7b00000000003f76e7e7d4f0124f355511112000000006c77fd8fd7b0114f111111000000001f767feec5f0314f3000000002d236a56d5b0112f311000000006f97fefff600211f3332000000007fb7effff5f8014f322000000007d83ee5f72f82000000006bb35fdaf6d0021f1000000007fb7bff7f7f8214f331000000000037bffff7f0214f000000002da76bd6f7b0112f23553000000001cc67bcef3202000000005ed6b5af7340322f000000007ed7fffff7fc116f311000000005fc7fefff400211f0000000065c79f3e74c010000000078e5ebd7a740322f000000005be73b7ef76e3000000007f257fe5b7fc124f2000000007fe3f7fff7fe210f322000000006fe7fdfff7be014f21000000005fe7eefff7fe213f22000000007be7ff7ff7ee014f2000000002f857cabe55e3000000007767bbbdd5ee021f32000000007fe7bfeff7fe214f331000000000027effff7fa213f3000000001de7700ef7b8112f35111211000000005ef3bdef73c0012f000000003da37bdef7b820000000077b1ef7bd6f0022f000000006e51def725ef10000000077b1ef7bd6f7022f11000000007b92b7bdc75b0000000005ef2bdef73de322f1000000006f739677b5cb10000000077b1ef7bd6f7022f11000000001dc3718ee1b82000000000f63cef7b5e7022f310000000001d2f6bce77b00000000005e37bdef73d222f0000000000e37bdef7ad2000000000073def7b5ef022f3310000000000037b5ef3bd0000000000013bdef73dc322f000000007ab0ef3ff561117f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s11c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,11),(2,35)] 0 42 71 0x3000000001e77bdef70003000000003d677bdef000222f22112000000003de77bdef000212f42122000000003bf7e7dfb000313f141000000003ff7ffb7f000311f000000001ed5bdeb60003000000003de77bdaf000222f4000000003b7755e37000117f000000005af6adef700010000000019e77bdef400222f000000005ef3b9ef70001000000004f73def7b400022f11000000005bf1effff400117f1000000000de7781ef4002000000004ef79def7000022f000000006b639ef7b4001000000006bd4f7bde600022f000000006d73d677b4001000000002de77bdef600022f45511110000000067b5ef7bd600012f000000006bd6d73de6000000000004ed7bdef7200322f211122000000006f73def7b400012f1122000000006df7efff7600011f110000000067a5ee7bd6000000000004ef7bd6f7200322f1000000004ef7bded72003000000006bd4f7bde600022f111115000000006f73def7b400012f000000002f73d677b0001000000000ef7bdcf7200022f4000000004890ea3db000117f34510000000073d7fefff700211f345211111520000000071f367cf9700312f210000000077d7befff700211f43410000000077f7ffbbf700313f3510000000077d7feeff700211f10000000077f7bffdf700214f510000000077d7fefef700211f0000000011e7318cf700112f310000000073f7fffbf700313f315151000000007b73ff9ff480311f1000000007be7fffbf780313f21000000007bd3fefff780211f321000000005bf7cffff780213f2000000007bf7effef780314f3000000007bf7fffbf780313f315151000000007bf3ff9fb480311f1000000001bf7effff580213f0000000010630408318020000000021214bd29480122f = true := by
  decide +kernel

theorem seed11 : checkOwnerSeed 36 11 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s11c1).app ((Cheap.HC.of s11c2).app ((Cheap.HC.of s11c3).app ((Cheap.HC.of s11c4).app (Cheap.HC.of s11c5)))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,11),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s12c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,12),(2,35)] 0 0 13 0x150000000077f7ffbfe500311f1000000007bf7fffbe780313f1000000007df77fffe7c0214f2113000000003fb7dfdfe7e8213f31000000007a844f50c1ea2000000007d75bfaee7f5324f321000000003ff75fffe7ff213f332000000007fd7fffbe7ff014f3000000001af05334e0a62000000007777bdeee77b020f51113000000003fb7dfdfc7ef213f10000000007d5b4faa69f0000000000de7bbbde677124f310000000003f7dfffe7bf213f300000000719477b8c63b112f1155000000003bf7efdfab00312f11111400000000160458b162c42000000002b56ad5aa168322f333333000000003bd6f7bdeb7b112f41000000001fb77fffedf8214f3000000001fe7ffffedfe210f2113000000001fb5dfdfedef213f3000000001ff7efffedff014f33000000001fa4fd47e93f2000000001ef3f79facfd021f2000000001fe7fffdedff014f41000000001906c87641b20000000001fb1fd8fcc7f121f3000000001ff7dfffe5ff213f1113000000000fb7dfdfecef213f333000000001b84e79dc473112f31000000000df77fffeec0214f1000000000f777fffeef0214f31000000000ff5dfffeeff213f321112000000000fd757fbeaff114f3322000000000ef7ffdfeefb014f31000000000ff7dffeeeff213f1000000000ff7dfffaeff213f333000000000954d79cae6b112f50000000004771dcf2b0030000000001d6b7bdef40222f0000000005f7ffffef7f116f333410000000003b7fdbfefbf211f3330000000003d6f7bdef3b112f33333330000000001d6f7bdef5b112f30000000000f7dfffefef114f1000000000016e7bdef702000000000035ee7bcef0022f30000000000677adee7b50000000000056f3bdef73222f114400000000007392f7adc10000000000056e7bdef63222f000000000037dbdfede7114f20000000000377fffeffb115f1000000000013ffff6ffd014f4000000000015fdffeffd211f41141000000000016f7bdef79212f1000000000016d73def792000000000013def7aded022f2000000000017feffefdd014f20000000000177f7feffd214f1221122000000000016f7adef79212f11114000000000017fdffef7d211f40000000000177fffefbd214f100000000000739ce638c1000000000016f7bdeb69222f441144000000000016f7bdef71212f40000000000077fffeffc214f0000000000105e4c2f24114f2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s12c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,12),(2,35)] 0 13 19 0x300000000f7f7fffbef00313f333333330000000073d6f7b9ef7b112f300000000dff7fffdec00210f43100000000ff97fdfdeffc211f300000000fff57ffdefff214f300000000fb97dcbce5f7200000000f7779bfdcfee121f332200000000ff77ffedeffd014f3000000003ff7dffdebff213f3000000000ff77ffdeeff214f323000000005bd4d7adea6b112f3333000000007a864f50c9ea200000000cff779feef3f124f2100000000ffb7edfeefff211f3200000000fff77bfeefff214f3333333000000007bd663bcef31112f41500000000f7f7ffbf6d00311f30000000083060c1820600000000007eb5fbf76fd8222f33200000000fff76fff6fff214f32200000000fbf7ff7f6fef014f300000000fff7fffb6fff210f31100000000fff77ffe4fff314f333000000007396e7394f73112f333332100000000ffb7fd7fafff211f3333000000007bd6f73daf7b112f3433511111400000000162458b142c520000000052a54a950a54300000000993064c98326132f300000000d9f6eb3fcf67100000000f6f3eede4fdb324f3200000000fff77f7fcfff214f300000000fff7fffbcfff210f11200000000de76fbcdcf79100000000fee3bfdc47fb024f3000000000ff77fffceff214f3330000000073d4e739ce73112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s12c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,12),(2,35)] 0 19 27 0x200000000b5e77bdee700100000000f7b5eb7bce00022f300000000fbf77bffef80214f1300000000fef7f3ffafe0011f2200000000b5a5695ac6b5100000000def7b9ef6bde022f122000000000bd6f2bdee7b20000000007b5eb7bcef7022f30000000003d6f1bdef3a20000000001c77bdee7bd022f200000000b2d7d96fecb7114f34333300000000fbe7fdffeefe113f3300000000fbf3fdffeeff113f33300000000fbf77dffeeff113f33200000000fbf7fcffeeff113f33300000000bff7ddfbefff213f333000000007bf7fdffe6ff113f3000000001ff7ddffedff213f330000000003f7fdffeebf113f30000000073c274b9e53b112f3332300000000fde7feffef7e113f32300000000fdf77effef7f113f32100000000ffb7fc7fefff211f3333000000007df7feffe77f113f333000000007bc6763de73b112f200000000dc773d6f2b80300000000f5b5ef7bcec0122f3300000000ff67ff7febf0111f3100000000ffb5fd7feff8011f3300000000fee7ff7fefbe114f3300000000ffe3ff7febff111f3300000000ffe6ff7febff111f3300000000ffe7bf7febff111f000000007b56f73daf7b000000000f7b5ef3bcef7122f3300000000ffe7ff6febff111f3333200000000dff6df77edbf011f3200000000fef7ff7defbf114f3300000000ffe7ff7f6bff111f3300000000ffe7ff7fcbff111f52000000003ff7ff7fe7fe110f2000000000056f73def732000000000035ef7bcef7122f000000000016f73def792000000000015ef7bcef5122f331000000000006fb7fcffe011f00000000f922bf2547e4015f2200000000b5677b9aa78000000000079d6f7bdef40222f0000000086653d8362903000000007b56f7bdef70122f2233333000000007bd6f7bdef7b112f3300000000bde5539ee2a90000000007ad677bd6f7b222f21300000000ef53deb7adef0000000007bd6f6bdef7b222f3000000001ef1bd8f68de0000000007bd6f7bd6f7b122f0000000039c6739ca739100000000ef73deb7adef022f23200000000b9765cbf2e5f114f33511113500000000f1f3e7cf8f00112f3100000000ffb77fdfeff8214f300000000cbd5d95aab2f000000000bef577dfeefb124f332100000000ffb7fd5fefff211f300000000ddc7db99eb77000000000bef777dbeefb124f3100000000fff77fdfcfff214f3000000000ff3ffdfeeff111f33000000007394f719ce7b112f343300000000ffe77fefeffe214f3300000000ffd6ffefeff7113f3333000000007ff77fefe7ff214f33000000007bc6f7ade77b112f333111100000000ff94fff78ffc114f32300000000ffb7bff7effe114f333333000000007bd6b7b5ef5b112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s12c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,12),(2,35)] 0 27 34 0x433113000000007ef5fbf7efc0112f23114000000007ed5fbf7efdc212f333300000000d5f5fabe6f57300000000efe57dfd2fbf124f33000000007ad4f7bd6f7b112f33000000005ff6fff7e000111f3323111400000000162458b162c5200000000ab54ad5aa56a322f22000000007ff6efffedff014f3200000000fff67bffefff214f333111400000000062458b162c52000000000b56ad5aa46a322f3340000000000367fffeffb214f3000000007bd4e3bdee71112f343100000000feb77dffefe0211f333333100000000ffb77dff6fff211f1112000000003ff35ffdebfe213f33000000007ad677bd6b7b112f300000000e9d3b76ecd801000000007af5abd7af00322f33000000007fb7bfffcff8113f33333300000000fff73fffcfff214f33000000007b96b7bdcf7b112f223300000000faf7dffeefe0111f300000000ff77dfffebf0114f300000000bfd7dfffeffc113f300000000e5f3dcbeeb973000000007ef38fdfe1fb124f3333300000000fff75fff6fff214f313200000000fef7dfdfabfb114f30000000005f7dcbee9973000000001ef78fdfe1fb124f33000000007a52d7bd2d7b112f333300000000f7b7eef7ef00014f333300000000faf7efdfaf60113f2000000007bd667bdef7b200000000f7b56f7bcef7122f300000000bde36bdee5bd0000000007bd6e3bdef7b222f12200000000ef728ef7ad4f000000000f7b5ef7b8ef7122f000000001394e739cc731000000000f73cef7adef022f32300000000b6f34b79adbc114f33300000000dfb7f5ffec00211f23300000000ffd777ffeffc214f333300000000fff6b7fecfff314f32200000000fef7e7ffaffd111f3200000000fff777efefff214f300000000fff777f7efff214f33333000000004bd6a7a5ef53112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s12c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,12),(2,35)] 0 34 41 0x111000000002e54b972e0001000000005ab56ad5a000322f4333300000000b6e5bf6deb60000000000fa77db3ecde0321f32200000000feb7fdefefe0211f31000000003ef77fffebe0214f3000000005ad6f72deb60112f3100000000f777efffef00310f4000000005334ca778940000000000fd37bfaee7f0324f300000000ff75ffffeff0210f32211200000000bb77cdffeef0213f33212200000000ff67effbcfd0310f351111100000000fd77bfaec7f0314f51114000000000e75fbf7eed0212f3000000007314e7b9ce70112f232000000007394a739ce70100000000deb7bdef6bd8022f0000000094a5094a4290100000000ef33def7ade8022f000000007b9677bdef38200000000f7b5e77bcef0122f1100000000d7b56f6bceb00000000007b96f7bdcf78222f13000000002fb797dbcbe8114f4111300000000df97fbf3ec00114f300000000fed7ffffefe0210f2100000000bf57dfffeff0213f332100000000bfd7deffeffc213f3200000000ff57ffefeffc014f3100000000ffd77fff6ffc214f11200000000ffd3fffe2ffc314f21100000000269735f9abcc2000000003e57f2bf81fc121f10000000007d77fffef7c214f3000000005a56f6ad2b78112f33100000000fde77fffefc0214f33333100000000ffe77ffeeffe214f541140000000006e5fbf7ef5e212f30000000079c6f7bcef7a112f4000000007690ab3b4e00000000000c773dee7ad00122f400000000bde37b5ee780000000000ed73def7adc0122f000000007952d7bcef60200000000de73bdef6bd0322f12000000007b8293bdc7482000000009eb3bccf6bd8322f310000000079c2d7bcef6a200000000ade379d6e7bc022f000000003a50f59d2f7a200000000f7b1ee7bcaf7022f000000005bd2d7adef7b200000000ef735ef7adaf022f000000006933d6348def100000000def3b5ef6bde322f0000000079d0f4bcee7b200000000def3bdef6bde022f10000000079d2d73cef6b200000000f731ed7b8ef6022f1200000000ef72def3ad6f100000000f7b1cf7bcee7022f1200000000e77246f32d231000000009ef3b5cf6bda022f1000000003d825b1ec72d0000000005ee3bdef61de322f000000002f73daf7a9ed1000000001ef3bdef6bde022f0000000009d2d7bcee6b2000000000ef3bdef6ade322f1000000000310d7958e6b00000000006f3bccf6b5e322f00000000016346f3a58310000000000f3bdef6bde022f10000000000735ee7adaf00000000000d2f7adef6b222f000000000063cef7a5e71000000000052f7adef73222f144111000000000012f7bdef7b012f00000000b121d47b6243117f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s12c6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,12),(2,35)] 0 41 71 0x311150000000077e7eefde000014f111000000007bd6f7b9e00020000000077b5ef7bc000022f000000003ce75bde60000000000007bd6f7bce000222f0000000037f5dbfae000114f5155000000003bf7efdfa000313f3500000000bef7ffbfe800311f422122000000009ef7bdef6800012f14515500000000bbf7efdea800313f0000000036f6aff6e800117f11115000000005ef7bdef6000312f200000000ccf79dee6800300000000cf53def7ac00022f31155100000000def7bdef6800312f51115200000000ded7bdef6800312f1200000000dff77fbfec00311f2122200000000def7bdef6800012f1400000000d6f7bdab68001000000005bd6f7bdec00022f5500000000c6d79d4368001000000009ce77bde6400022f2112200000000def7bdef6800012f2000000005b96f7b5c800200000000cef7b9e76800322f000000005bd2e7bdec00000000000def7bded6800322f000000009de57bdee400000000000def7bdee6800322f00000000cef7b9e728003000000005bc6f7bda400222f5000000005b56e7bd8800200000000dcf79dee4800322f0000000046d62b848c00117f43421200000000ef57ffeeee00314f3341211200000000e5f7feb6ee00314f340000000026b735f9aa002000000002fd3fe9fe000321f000000006b56f7b5aa00112f334433221120000000076f5fbb7ef00212f340000000073d4f7bdee00112f35100000000fab7fdffef80211f32112200000000f3f5bfbded80311f335522200000000bb76fdfbe780012f200000000fbf7ffbfed80311f4500000000fbf7fffb6f80313f1000000000bf7dfffee80213f3000000007ad4f5bd6e00112f343100000000fcf77fffefc0214f3333200000000fd77ffefefc0014f300000000fdf7ffff6fc0210f41110000000004f5fbf7ef40212f0000000058d6f7ad6f40112f = true := by
  decide +kernel

theorem seed12 : checkOwnerSeed 36 12 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s12c1).app ((Cheap.HC.of s12c2).app ((Cheap.HC.of s12c3).app ((Cheap.HC.of s12c4).app ((Cheap.HC.of s12c5).app (Cheap.HC.of s12c6))))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,12),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s13c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,13),(2,35)] 0 0 11 0x331133000000001af7bdef5b80311f51000000002f77f7ffdbf0113f235111143000000000421084210843000000001ad2b5ad4b5a121f2530000000037f6ffdfdbff010f1311342000000001ef7bdef59de111f2000000003b63ff5fd9f7011f1000000000ff7efffdc00114f0000000014a5294a50803000000000e73def79de0121f511140000000019004c8004403000000000377b1bfd8d0123f212000000001ff5eeff9dff114f21112000000001f75bfbedddf013f000000000d635ad295ad1000000001394e739cc73021f000000001084210800103000000000f73def79def121f1000000000ca08df25cba0000000000bf37f6fccfd120f000000000e77febb9cff011f2414000000000f77effddebf010f22000000000ff7bfefdeff213f414000000000fd7fbff5eef010f0000000008421084000830000000007b5ef7bdcf7121f3411130000000007b5ef7bde77111f000000000ff3efcf5c7f011f0000000002f7bdef5b0030000000003d6f7bdcf00121f231111130000000003d4f7bdcf7b111f2210000000006f7defbdf7f110f2220000000007f5fbef9f7f114f531111130000000003d6f7bd4f7b111f00000000025294a5094a10000000005a56b5ac635221f0000000005a56b5ad23520000000003d6f7bdcb7b121f1000000000077feffdf77113f0000000003f5feef4b77011f40000000003f6bfffdfbf213f22111130000000001e77bded7bd111f0000000001e75bded7bd10000000003b5cf7bdeb7221f000000000294a5294a1200000000001e779ded7bd121f000000000375fde79fbd10000000003b77bf7cf3e024f0000000003b5ef7adeb720000000001e77bded7bd121f411000000000377effdcfbf110f44410000000001f3f7efdbbf112f0000000000677bded7b51000000000035ef7bdeb7221f20000000003f65df6cbb5011f441111141440000000000b5ad6b5ac0111f0000000001946739ce5320000000000f73def5bde121f2210000000001b7f7bedfdf110f111420000000001f77dfb9edd013f40000000001f7bfff9fdf213f0000000001b5ef7bdad720000000000f7bdef5bde121f1000000000017ffbfdfdd113f0000000000f77fbb9bdd011f4110000000000d3fbff5fef110f0000000000f7bfffdfef213f3111311000000000073daf79def111f000000000052d6b58d6b00000000000b5ef79dee7221f40000000000f7bfffddef213f0000000000f3bbfdddef011f4441140000000000356f7bdef7211f221112000000000035ef7bdaf7211f000000000052d6b58d630000000000035e77b5ef7221f441114000000000035eb7bdef7211f000000000077bdef5bd63000000000035ed7bdef7221f44111124000000000035ee7a5ef7211f000000000077b9e75bd43000000000035ef73def7221f241114000000000035ef6bdef7211f000000000046739cc7310000000000035ef79def7221f000000000077bccf5bd63000000000035ef7b5ef7221f000000000077bccf59d63000000000035ef7bdcf7221f41000000000055bccf4ad630000000000356f5bdeb7221f000000000077bdef5bd63000000000035ef7bded7221f14111114000000000025ef5bd6f3211f41411000000000015ef7bdef5211f300000000007760f15cd0110f4000000000037afffdffb213f0000000000256b5a56b12000000000016b5ad4b5a021f1000000000037feffdbfb110f000000000037efff5bfb011f000000000015ec7bdef5200000000000779ded7bd121f41000000000017f6ff9ffd110f000000000006318c43180000000000011cf5bdce5221f2212000000000013f7eddfbd212f411114000000000015ef7bdeb5211f000000000015ef79ded520000000000077bded79d121f414111114000000000014ef7bce71211f000000000005ef7b9ef420000000000077bded7bc121f000000000017fcdddf98110f22112000000000007fcfd9ffa210f4000000000007bfffdff6213f000000000007fbff9ff6011f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s13c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,13),(2,35)] 0 11 22 0x56b5ad4b50003000000013de77bded000121f000000007394e719ce00200000001b9e77bded780121f300000001ffb7ffdfdfe8113f23300000001f7f2ffdfdbff110f2000000017bb3ffdfdeff011f5100000001bbf77fefd800110f3331313300000001def5bdef5bde111f3300000001ffd7ffeedff7113f43000000000777ffefdf7d114f3000000000037feefdffb210f00000001bff5ffeedf7b011f15100000000ff37ffe7c000114f00000001094252948400100000001def7bde75800321f00000000108421004200200000001e773def79d00121f000000007294e731ce60200000001ee73def79de0121f231133300000001ef73def79def111f3300000001ffb5fff7dffe114f22111300000001ff967ff3cffe114f000000007394c731ce73200000001ef73def79def121f00000000b5a56b52d6b5200000001ef73daf79def121f000000007394e731ce73200000001ef73deb79def121f3200000001ffb7ffd7dffe114f222200000001ffa7fff1dffe114f3200000000ffb7fff7cffe114f2200000000d6f0db93cf3f011f223300000001fef75ffbdf7f110f2200000001eff77ffbdfd7011f100000000ffe7fffdc000114f5100000001b7f7fefddf00310f0000000094a5294852803000000017ad6f7bdcf60121f0000000084210840108400000000042108421084230000000139c6339cc739131f200000001ffe7fdfddfff114f22200000001ff77efbddfbf110f330000000000f3fffddfee113f00000000f6f7bdbddfef011f000000007394e738ce00200000001b9e77bded780121f51300000001df77fbfedf70114f000000013a429d204e90000000001dfb4efded7ef123f00000001fff7dffedfff114f000000007394e738ce73000000001bde77b5ed7bd121f252212220000000139c6739cc739000000000b5a56b5ad6b5121f2200000001fb76df5edfb7011f51500000000ff73ffef4000114f1000000017ff3ffff5000114f00000000dd75dbee1b40300000001fda2fff55fc0124f2200000001fff3ff7f5fff114f000000007394e7394e73000000001def7bdaf5bde121f200000001fff3ffdf5fff114f100000000fff6ffff4fff113f222000000007df7ef1f4ddb011f51100000001aff5f7ff9e00114f000000007394e7398e00200000001eb73def79d80121f000000007294e7398e60200000001ee73def79de0121f1133113300000000210042108421200000001ce731ce719ce121f33300000001ffb7f7fe9fdf010f300000001d7f3ff2f8f6c0000000017ee7dd7b9f77120f00000001084210800108300000000108421080210000000000e731ce739ce7131f2343000000000007fdff9ff5110f00000001eaf7777b9fbd011f11100000000fde77ffdcfc0114f22521111000000001fd78fffc7fc113f0000000094a5294a42942000000007bc6f7bdcf7a121f521300000000dff3f77fcffd110f251300000000dff3ff7fcffd010f553131133000000001084210842100000000006b52d6b18d6b121f200000000fd87f57bcffe011f0000000005214a5294001000000005ef7bdef5000321f21311114000000003ce77bded7a0111f22211111144000000004bd7b97ed72c114f000000007ff7bfffd7ff114f212000000007ff39fff57ff114f2000000007ff7afffd7ff114f34000000003ff7feffd7fb010f21000000005ff7efdfd7ff113f11000000007ff7bffe57ff114f51111142000000000de77bded6bd111f0000000002108421004230000000005e77bded73d121f131130000000003f7e6fbd7bb210f000000005ed78edf563f011f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s13c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,13),(2,35)] 0 22 37 0x3311133400000001bce77bded7a0111f1400000001ffe3fff7dffa113f00000000420084210842000000001bde67bded7bc121f2213124400000001bde77bded7bc111f33111334400000001bde773ded7bc111f000000007384e739ce72000000001bde77b5ed7bc121f00000000e7863e9fdbfe0000000017ee7dddb9f76120f211000000000007feffdff8210f00000001fee2775fdbfc011f2220000000094a1294a5294200000001ef63def79dee121f3311331300000001ef73daf79def111f00000000ea71eebf97fe000000001dfb3f73ecfdd120f22000000016db3b6dddb6e100000001f3b3f9dfdcef023f3311332200000001ef73def69def111f000000000080210842100000000000f73def79cef121f000000000390e739ce332000000000021084210843000000000352d6b58d2b131f40000000000f3bfffdfef213f0000000077e3fb9edeaf011f222200000001ffe5fefd9fff114f2322112220000000139c4739cc739000000000b5a56b5ad6b5121f00000000b5a56b4ad6b51000000015ad4b5ad4b5a021f43111120000000077b5ef7bd6f7111f24000000000075bfffdff7213f00000001bff5fecfd777011f220000000094a4294a52902000000017b96f7bdcf78121f00000001fff67fffdfff114f300000001fff6dfff5fff113f00000001ce729ce719ce0000000017bd6f5bdcf7b121f333111331000000017bd6f7adcf7b111f21100000001fff4fffe9fff114f1000000007ff6ffff57ff113f0000000000200842108430000000003d6f7bdcf3b121f00000000dfb65de6d7bf011f333300000000baf77effc000310f000000008ff55e7cde00300000001e9f73fe7dc00120f0000000073946739ce73000000001bde77b9ed7bd121f33000000009ef55e78dbaa300000001f27759fbde7d020f40000000001f73fffdfdf213f00000000eff77fbbdfdf011f222231334400000001084210840108300000000d6b52d6b5ad6121f300000001fcf79ef3de7f100000001a9f7baffdfdb020f2313400000001ff77bfef97fd114f0000000000421084010800000000000b5af7bdee7221f00000000001086318c632000000000077bdef5bd6121f00000001f3f73efd9fe7011f3500000001bef7dffbd800110f25533300000001f3e7dfbf5e80112f0000000139c6539cc739000000000e731ce539ce7121f3100000000fff7dffedbff114f3134000000006ff7ddffd3bf114f00000000005294a509421000000000035cf7bdef7221f000000019bf7dfded7f7011f2232000000017ff7effbddff114f200000000084200840108000000000f7b5ef7bcef7121f30000000007f7efffdd7f114f1000000000037eeffdffb210f00000000fdf7effb4f7b011f3300000001f7b7f7fedf00110f20000000094a5214a52942000000017bd6f73dcf7b121f23130000000007b7f7fedf5f110f4000000000017f7ffdbfd113f00000001f6f7f77f9f7d011f53333000000017cf5fbf7cfc0112f200000000e731ca739ce7000000001bde76bded7bd121f200000001fd77ebffdffe011f2223331332000000001ef7bdef5bde111f00000001fbb7fdffcbff011f2200000001ffd7feffd7ff011f13311300000000e7b5ef7bde00111f23500000001bec346021fba200000000dfc3fb7f4fec120f223133300000000f7b5ef7bdef7111f33000000003ef7ff7fdbbf113f00000001efe5ff7fdbff011f5111500000000ef75efbdc000110f2300000001ff77bfbfdfdf113f33000000001f77ffbfdddf113f00000000fff7bfbfddff011f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s13c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,13),(2,35)] 0 37 46 0x5394e739cc00200000001daf7bdef5800121f21100000001d7d7faffdc00114f51152000000015ff1bffcdc00013f22152200000001def7bdef5800111f00000000010042108400200000001def7bde75800321f00000001dbd4fdf7dc00011f00000000010042108400200000001cef7bdef5800321f5500000001eff5ffbfd600010f2100000001aff77effde00310f5500000001eef7dffbde00010f5500000001efb7f7fede00010f1200000001eff7f7efda00113f21000000000ff7fdffdc00114f00000001cff557ebdc00011f3100000000b7f7feffc000310f00000001004210840100000000000f3b5ef7bde00121f211411400000000f6b5ef7bde00111f5150000000177e7fdff9f00010f100000001f7f5feffdf00114f51100000001f6f6fedfdf00014f2100000001b7f77effdf00310f55500000001f5f7bff7de00010f1200000001f7f7fbbfdd00113f0000000152d6b5ad4b00300000000f7b5ef79de00121f311311400000000f7b5ef7b9e00111f000000006310c6318c00100000000d6f7bdef4b00321f0000000014e739ce510030000000017b5ef7bdc00121f00000000f2e43fbd8d00011f1500000001bbf77fefd800110f5100000001baf7feffdf80310f00000001294252948500000000001daf79def5b80321f5500000001fbb7f7fedf80010f000000017bd6f5bdcf00100000001daf7bdef5b80321f2100000001faf7ff5fdf80114f00000000210042108400000000001daf7bdee5b80321f0000000001a56b5ad6802000000000bd6f7bdce00121f00000001baf7d5dede80011f2100000001f5f7ffbfdf00114f00000001d8f7bdef5b80300000001b9e77bded780121f5211000000013d77febfdfc0310f000000007194e739ce40000000001bde67bded780121f200000001fdf7bfbfdfc0114f200000001fdf7efbfdfc0114f200000001fdf7f7bfdfc0114f11500000001fdf3ffbd5fc0114f21140000000001f7bff7de80110f00000000f176a7fd5f80011f3131500000000def7bdef4000111f31115000000015ef7bdef5000111f1500000001bef7dffbd800110f1100000001eef7dffbde00110f100000001f0f77e5ecfc0300000001dc97fbd3df40124f5000000013eb2e7fe5ce0300000001f2b7fe5edfc0124f00000000200042108420200000001ded7bdef5bc0121f55500000001faf77fefdde0010f2200000001b6b7f6d6dec0300000000aef7d5ffdaa0024f35500000000fed7fbff5fe0010f555000000017ee7fdff9fe0010f200000001fef7fedfdfe0114f000000017ec5ef789de0300000001f0f7fe1fdfc0024f100000001fef7ffd7dfe0114f00000000200042108420000000001def7bded5bc0121f100000001fef7ffdedfe0114f100000001fef7ffdf5fe0114f511200000001bef7f6ff97e0310f5111115000000007e75dfcf93e0114f10000000000f7bfffdfc0213f000000002c97707417c0011f1500000000ff77effdc000110f00000000100421084200200000001e773def79d00121f11100000001ff35ffef9ff0114f22200000001ff77bbefd7f0114f51112000000017f75bfbedfd0013f00000000100421084210200000001ef73def59de0121f000000001314e739cc702000000000f73def79de0121f00000000f737fbbdddf0011f3400000001ffb7f7fedfd8010f00000001eea6f5575ba810000000179b7bcffde78023f200000001ffb7ff77dff8114f51200000001f7b7fef7dfd8114f24114430000000007b5ef7bde70111f00000001ffb7f577cf78011f100000001ffc7fffbdffc114f00000000d695ad6b5ad40000000017bd6b7bdcf78121f33400000001ff97f7fedfdc010f2511200000001bfd7f7f3defc114f33121312000000017bd6f7bdcf78111f0000000079c34f3c41e43000000003f97f7f3d6fc124f31111314000000003bd6f7bdcb78111f1340000000000d7feffdee8210f00000001ffc7b6f5d3ec011f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s13c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,13),(2,35)] 0 46 71 0x5100000000eff75fffc000114f2100000000bf77feffc000310f2200000000bff77effc000310f2100000000bff7febfc000310f51100000000dff7dbefc000114f51500000000ff77dfebc000114f00000000ef777fabc000011f1000000007ff7efffc000114f255000000017bf77fefd000010f515000000015ff3ff7fc000010f0000000056b5ad4b500030000000139c6739cc000021f515000000017fb7eff3d000114f51111000000015ef7bdef5000311f000000007ff37f5b5000011f1000000013ff7feffd000110f1000000019ff7feffd800110f100000001aff7f7ffd800114f2100000001bff6feffd800110f51525000000019ff7cffbc000013f000000003394e739c800000000001bde77b9ed000121f2000000010ff4dfafd800011f = true := by
  decide +kernel

theorem seed13 : checkOwnerSeed 36 13 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s13c1).app ((Cheap.HC.of s13c2).app ((Cheap.HC.of s13c3).app ((Cheap.HC.of s13c4).app (Cheap.HC.of s13c5)))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,13),(2,35)]) (q := 23) (rest := [11, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s14c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,14),(2,35)] 0 0 17 0x435100000002ff777ffebff0213f51100000002ffd77ffabffc213f3200000003fff5dffebfff214f200000003fff5fefebfff214f3100000000fff5fffeafff214f3300000001ef53def6adef112f45000000037ff7fffb3000313f35100000002fbf77fff3f80213f5111100000002ff757ffa3ff0213f5100000002ffd77fff3ffc213f332200000003bff7f7ff3eff014f35221200000002dff76fbf37ff213f3200000003fff5fffd3fff214f100000000fff77fff2fff213f333000000016b53d6b52deb112f3100000001bff5ffff9800214f00000001cb73def59c00200000001def7bdef1800022f00000000d2b5ad6b1a801000000017bd6f7bd8f00022f0000000097b5ef4b9ef7000000001ef71def79def222f2400000001a5c779d287bc000000001ef735ef79def222f11100000001ef73def39def200000000f7b5ef7b9ef7022f100000000a5214a5284a51000000007bd6f7bd8f7b022f0000000056b5ad6b12d61000000006b73def595ef222f1000000000f72def79c6f20000000007b5ee7b9ef7022f3000000009bf54dfa86fd114f4511400000000fb77efdfaf70212f33333300000000ef73def7adef112f111000000006b73def5b5802000000007bd6f7bda700022f0000000077a5af7b96d70000000006f71def7b5ef222f10000000056d7016b23903000000006f63deb7b5ef022f11000000006f73def3b5ef20000000077b5ef7b96f7022f1000000006f73daf7a5ed2000000007bd6b7bda75b022f430000000007b5cf7b96e70000000000b73def5b4ef222f3000000001bf54dfaa6fd114f510000000016b5ad6b1a001000000000773dee7b900222f000000002f71def7b9ef2000000001ef5bdef3bde122f3000000002f739af7b9ed2000000001ef7bd6f3bde022f0000000016b5a96b1ad61000000003de77bdeb3bd022f000000003de77adeb3bd0000000001ef7bdee3bde122f000000002f73daf799ed20000000037b5ef7b9af7022f30000000037f53bfe99ff114f000000001094ef080c000000000000773def7bd00222f0000000017f7ffffbdff116f1313000000000ff37ffdbefe114f3333333000000000773def7bd6f112f30000000003f77fffbfbf114f000000000171def7bdcf20000000001b5ef7b9ed7022f3110000000000739ce738ce10000000001b5ef7b9ed7022f0000000001f57dfebedf114f333333000000000073def7bdef112f4000000000055ffffbff4214f14400000000007777ffbff5211f111000000000035af7a9ed70000000000073de77bde7222f11222222000000000035ef7b9ef7012f1000000000056f7bdaf730000000000073def7ade7222f441111000000000035ef7b9ef7012f412000000000077efdfbf76213f00000000006773deb7b10000000000073def7bda7222f1344000000000007f7ffbff4211f0000000000535c29ae14114f222 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s14c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,14),(2,35)] 0 17 25 0x3100000003bff5feffb800214f2000000019cf7a8cf3bc0300000001ed73def7bdc0122f00000001ee73def7bde0100000003def7bcef3bc0022f2400000003a5c778d2a7bc000000001ef735ef7bdef122f113300000000ffd7feffa7ff111f0000000003d6f6bdaf7b0000000000773def3bd6f222f200000000a4c4526629330000000021cf70e7f873f124f500000002fff7ff3fa000311f00000002d7b5ef7b9c00100000003def7bd6f3800022f00000002d2b5ad6b1a801000000037bd6f73daf00022f00000001ef53de77bdec200000002f795ef7b9ef4122f00000003fff5ff7fbfff214f3100000003de97bd6f0bde0000000016f73dc37bdef222f100000001ef73de73bdef200000002f7b5ef7b9ef7022f1000000003de77b5eb7bd00000000077b5ef7b96f7122f33300000002dbd56d6ab6f5114f00000001eb73deb7bd802000000037bd6f7bdaf00022f12000000036831b4189a0c000000002f3e779b7bcfb124f433300000003feb7ffdfbff8114f33333300000001fef7ffdf9ffb114f3300000001ef33ded79def112f4435100000002ff777fefbff0213f333222200000003ffd5ffaebff7113f33330000000000f5ffefbf6f111f000000016f73dea7bdef112f312000000036bd6b7b5af58000000001ef53def7bdec222f00000002f5b5ed729ef6000000001eb71def5bdef222f1100000001ef73dee7bdef200000003def7bde73bde022f00000001084210802108100000002f7b5ef739ef7022f400000001eb73def4bdef200000003bd677bd6b7bd022f34114000000007ef5fbf7a7df113f3300000002dfd56fe2b7f5114f34100000003fdf5fffbbfc0214f00000001ff63bff837f03000000037d57efabbdf0124f321300000003fef777fbbffd211f32200000003bff7f7fbbeff014f33300000003fff5fffabfff214f332300000001ed7356f2bdab112f44351100000002e3371db8adc01000000039a74d7e4bf30221f5100000003fed7f7fdbffc211f32211100000002dff66ffdb7ff213f11300000000d9f79b3db367000000003fd87dfb1bff6124f5114200000003eff6f7ddbdef010f3200000003fff5ffbdbfff214f3531400000000efe7fdfdafbf114f3441430000000007f6bff5bf2f111f23000000016f52d6b5ad6b112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s14c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,14),(2,35)] 0 25 33 0x43513400000003df76fbff9f70114f333333140000000006f6f7ffbf7d211f40000000000f67fffbfef213f00000001ef72def7bd6f112f433300000003e7f77ffbbf00111f3333100000003eff77dffbfbf014f200000003fff57effbfff214f3100000003fff57ffbbfff214f110000000015e442bc98572000000003f763fef83fd124f33300000001e7735cf3b9ee112f22200000001ef739ef7bde0200000003de77bdef3bd0122f210000000373c6b7b9a77b000000001ef7392f7bded222f2000000027bd6b73daf7b000000003def7bdaf3bde122f3100000000ef739e73bdef200000002f7b5af7b9ef7022f2000000002f739af7b9ed2000000001ef7bdcf3bde022f33300000002ed7536babb5d114f32200000002f7b54f7b9ab7000000001ef71d6f7bdeb222f3113200000002f5b5cf7a9ef7000000001ef33def39def222f133000000002de74bd6b7b50000000006e73def735ef222f3300000002dfd54feab7f5114f33000000036ff7efffbc00114f223300000002d4772d6a3bde3000000016f730eb7bdcf221f35100000000d3b464699a320000000016f738eb3bdcf221f330000000000a005002801000000003ee5762fb97dc121f25000000036ff7f7ffb000113f22300000003fe77f7ffbff0111f33400000003fef777ffbffd111f313300000003eff7b5febfbf314f333200000003fef7f7bfbffd211f3200000003fef7f7dfbffd111f33000000002ff7f7ffbbff113f3333000000012f731697b98f112f4433300000003f777fbffbdf0113f25113400000003cfd5f9ffbf3c114f3200000002fff77bffbfff213f3000000038f163878b1e3000000001fbf7eadfbf7e222f2200000003fef7fbdfbffb014f335113400000000cff5f9ffaf3f114f33300000001af535ad7adaf112f4500000002fbf7fdffa000114f1300000003bff5fdefb800011f53133000000039f76fdfbb400113f2223300000003ff97fdffaffc111f23134000000025e553d2f2a9e300000002f334ed799a77022f00000000633248319da5200000003def6bdef3bde122f231333400000003def7bdef3bde112f000000039ce719ce339c1000000016b73ccb5bde7022f000000027bd6f53daf7b000000003def7b5ef3bde122f00000002d6b5a96b1ad6100000003bd6779deb7bd022f00000000633348319da5200000003def7bdaf3bde122f33000000016f738cb7bdc7000000003def7bde73bde122f32200000000b7a4e45b9672000000003ded5bdeb2ade322f00000000633348309da5200000003def7bdee3bde122f00000000633348319da5200000001def7bdef1bde122f000000003de779deb7bd0000000005ef7bdef33de122f1144000000002333483199a52000000001ce739ce339c122f000000000725ed7b96f70000000000ef7bdef3ade122f0000000006b5ad6b1a5610000000003d6f5bdaf7b022f000000000373dcf7bdaf20000000002f7bdef3b9e122f000000000033dc359de72000000000077bdef3bd6122f41144000000000007bdef3bde112f000000008d9491b29236015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s14c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,14),(2,35)] 0 33 41 0x34100000003faf7f7ffbf80211f33200000003fef77fffafe0014f300000000fee7f63fb9e0300000003f697bcfda7e0021f35100000002fef77ffdbfe0213f3300000001ea735ef5bda0112f435100000003f677f7ffbf00211f3300000001df75bbeeb770000000003f375fe7ebfc0324f2200000001ff77bfffb7f0014f3200000003ff75efffbff0214f200000003ff57fdffbff0210f33100000003ff75fffbbff0214f3310000000001777fffbfd0213f300000001e7718cf3bcc0112f435511100000002fb377dffbef0213f100000003ffa5ffffbff8214f3300000003d437fa8fbf50000000001ff87bef1b7f8124f31000000007fb5ffffb7f8214f3300000001ef23def7b5e8112f4333100000001bfd5b7fab6fc300000003fbd0ff7b1fec124f200000003ffd57fffbffc214f31144200000003ffd74fffbe9c010f00000003ffd7fdffbffc210f2200000003f7d7feffbfdc014f3331140000000003d7efdfbf3c212f3300000001ef514cf7bca4112f22000000039ae7aded3800300000003ade773d6b000122f3500000001eb639ef5b580200000003b9e76bdeb380122f341100000001c803dee40de0000000003b4677bda37b0122f2100000003adc173d6a6b8100000001ef63def7bdee022f00000002f7a5ef7b9ef6000000003dee5bdef3bde322f0000000073c6f639af7a000000003dee6bdef3bde322f00000003bd0733de87b8100000003dee7bdef3bde022f100000003dee7bcef3bde300000001ef63def7bdee022f200000003b9677b5cb7bc100000001ef61de77bcee222f000000039de57b8eb6bc1000000037bc6f7bdaf7a022f00000003dee7bdcf3bde300000003bde77bdeb7bc022f1400000003b1e373d0b5b8100000003de673de73b9e322f00000001cf63dee3b5ee200000002b7a5ef5b9ef6022f1200000000e763d872bdec200000003bde77bdeb7bc022f541400000003cae7a9e53bd4300000003ade773d637b8122f000000006b639ef5b5ce2000000003de76bdeb3b4122f000000000ce79dee3ace30000000007a4ef7b9e76022f414000000000067efdfbf76213f0000000000266a9eb7301000000000027bdef3bda322f3000000011b60ae1236f0117f34313000000037bf3ffdfbe80111f000000031df0ffc7be00100000002fd33f9bf8dc0321f313400000003ef73fdff3fb0114f32200000003bff3f7ffbeff014f3100000003fff1fff7bfff214f100000003fff1fffdbfff214f00000002c583162c18b1100000001fbf3efdebf7e222f33300000001e973d6f4bdeb112f23300000003aff5ffefbe00111f433321400000003a2f507e8bf451000000039df4efe73f3b021f3300000003fff5fffbbfff214f33000000000075ffffbff7214f00000001e771cef3bde7112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s14c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,14),(2,35)] 0 41 71 0x4115500000001fef7f77f8000211f00000001ef73deb780002000000017bd6f7bd8000022f4400000001dff3ef1b8000117f4434200000002fff5ffbfa000311f5100000002fef7b7ffa000211f3212200000002eff76fbba000311f44400000000ef718cf7a000112f45515000000015bf7efdfb000313f000000036996f7bc80001000000016f73def7b000022f40000000371c6f7b9a0001000000035cf7bdef3000322f21122000000035ef7bdef3000012f1000000033b94f79da00010000000277b5ef7b9000022f5000000037fd7feffb000011f4000000017af56bd7a0003000000031fb77efd9000023f22220000000377e7dfbf3000013f0000000356f7b5eb30003000000037bd6e3bda000122f155000000027ff7fdbfb000311f455000000027ff7ffbdb000311f1000000017996f7bc800010000000077b56f7b9000022f400000002448751ed8000117f5100000001bef7f7ff8000211f3500000003bef7fffeb800314f33440000000397265cb93000000000001abd7ad5eb800322f33400000001ae73ccf73800112f345100000002dbf77fffbc00213f2211500000003d577febebc00314f43345100000002dff77ffdbc00213f00000001cb73def5bc00112f500000002eff7fffba000313f1500000003ebf7ff7ebe00314f500000003ef77fffbbe00313f3521100000001ebf7ef5fbe00212f331500000003ebf7ff7cbe00314f00000002481409240a00200000000e373de71bc00122f43432100000003f6f5f7ffbf00211f433100000003f7f5fffbbf00214f3300000001e771def3bc00112f000000007bd6f73d8000100000001eb735ef78000022f4400000001eb70def7bc802000000037bd6f7bdaf00022f0000000373d637b9af00100000003daf7bdef3b80022f00000001eb73ced7bd80200000003b9e57bdeb680022f100000001eb73cef3bd80200000002f3b56f7b9e80022f000000007bd6d73da7001000000005af7bdef3380322f00000001dbf2bfdbb780117f311000000037cf7f7ffb000211f451500000002f9f7ffbfbd80311f51500000003ed77ffdfafc0310f3500000003fdf6ffff9fc0014f32225200000002fdf3f7ef9f80012f300000003fdf7ffbfbfc0014f3100000003fdf5fffdbfc0214f33000000016972d6b5bd40112f = true := by
  decide +kernel

theorem seed14 : checkOwnerSeed 36 14 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s14c1).app ((Cheap.HC.of s14c2).app ((Cheap.HC.of s14c3).app ((Cheap.HC.of s14c4).app (Cheap.HC.of s14c5)))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,14),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s15c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 0 14 0x4521111500000000f977ebbf5d80311f500000001fef7fffe5fe0314f000000003870e1c3070e300000001f7e5dfbf5efd222f00000001d4327a864f50200000001ebf4fd7f1faf124f3352113300000001b7f7df6f5fbe010f100000001fff6fffd5fff213f3333200000001daf4bded5a5e112f4441500000000fb77ffee6f80314f500000000feb7ffff6fe0210f3100000000fff6fbff6fff213f32200000000fef7ffdf6ffb014f200000000ffb7ffef6fff210f100000000cfc779f96f3f0000000007f756fed2dfd124f1000000003ff3ffff6bff214f34000000000013ffff6ffd214f3000000009af7b9cd6bdc112f331111110000000046851a3460d02000000003850e1c3070c322f1000000007ff4ffff77ff213f32000000007ff7efff75ff014f22000000003ff7f7ff76ff014f32000000007ff3ffbf77ff214f31120000000054327a8647502000000007ae7bf5d67eb124f3414000000000df7efff76fb211f3333000000005ed5a5af62d2112f334000000003ff37fff7bff214f000000000a952a54295210000000037e79fbf7afd222f3340000000003f3ffff7bbf214f33000000001ef73def7b9e112f1000000001ef6ffff7de0213f000000001ff6ffff7dff213f3322000000001df7ffbf7df7014f33333000000001ef6bdaf795e112f333000000000162c48b162c20000000006a55ab56ad50000000000af5ead72e5e332f3333000000000ef7bcef7ade112f241140000000001e7dfbf7e80212f33320000000003f3ffdf7fbf214f3221220000000003e7dfbe7ebd212f3330000000000f7bdce7b9e112f30000000001b7ffff7fdf110f0000000000f3bdcf7bce2000000000073def73def022f000000000071def639ef10000000000b56f7b5ea7022f0000000000e72def73c620000000000735af73ded122f000000000071def53cef00000000000f79d2f7bce322f212240000000000f7bdef7bce012f222112000000000073def73def012f22111120000000000b5ef7b5ee7012f11000000000033d6d71deb00000000000f7bde77bce222f222220000000000b77efd7be7013f220000000000f7effe7feb211f4140000000000f7bffe67ef315f440000000000f7efff7deb211f1111144000000000077bdcf7bc6212f4000000000033ffff7feb215f44114000000000007bdef7bce212f0000000000f15c246de2117f4000000000053ffff7ff4214f3000000000027f53f29f5300000000005746fa77d3221f3322000000000077effb7ff3211f2000000000076ffff6ff7213f3311000000000037d2fb69713000000000036f99f7cc3223f3000000000057b5eb6bd2112f222 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 14 22 0x511500000002fdf7ef9f0000311f331300000007fcf7ff9e7fe0314f300000007ffd3ffdf7ffc214f2213300000007fe76ffcf7ff9114f3200000007fff3efdf7fff214f2223300000007fe77f7cf7ff9114f3200000007fff3ffcf7fff214f300000000fff3ffdf6fff214f33333300000003ded6a5cf6b52112f445100000007bdf7efef7800211f33322200000006fff7dfee7bff314f200000007fff3fbef7fff214f3200000007fff3feef7fff214f200000007fff3ffcf7fff214f33330000000000f5ffef7f6f111f443000000000017fdef7ef5113f3000000019ef798cf7bcc112f3115000000077f77ffe67000314f45100000007f9f7eff77f80211f1500000007fef3fff67fe0314f100000007fff2fff77fff214f3000000077bf776f76efd300000003fff7a7f77f4f020f300000003acf775976eb3000000007db77fb267f6d324f3511300000005fff7bff477ff314f330000000007f3fff77f7f214f333000000035af6b5a57b5a112f345100000005fef6fffb7fe0213f32200000007bff7f7fb7eff014f33322200000003def7b5eb7bda112f45000000077ff7fffc7000315f3551113300000003def7bded7bc0212f00000003def7bdad7bde2000000077bd6f7bd6f7b022f5512122300000003def7bded7bde212f000000077bc6f7b5677b100000003def7bde57bde222f00000007bd677bdc37bd000000003def7bdec7bde222f1000000000f32dea51d6f0000000001ef7bded79de222f30000000000f7bffd7fef111f000000033ef7ffa47def117f331100000007fee7fffc7fe0314f000000055a956ad42b54300000003f7c7dfbe7efc222f333000000005ab56ad42b56300000000f7e7dfbe6efd222f33200000003ded7bdee6bde112f41000000036ad356da36c0100000002bef5f7af3d60321f100000003fff37fff3fff214f351400000003abd7757b2eaf000000003edf4f5bf1fb7124f255112400000000fdf7f9fb3ff3010f333331330000000003e7dfbf3ebd212f3333000000000017efff3ff9211f300000003def731ef3b98112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 22 30 0x2243300000007ff73dfff7ff0214f2100000007bfe7dfff6ffe113f300000007fff35fff7fff214f333200000005fff6dfef7fff213f3400000006d3f7da777b4f100000006bdf7d7b67af7324f300000003fff3dfff3fff214f31000000001cf38e79473c1000000005fe44ff637fb223f333300000003ce671de7339e112f43000000077df7efff7000211f343300000007fdb7efff7ff8111f3400000007fdf5efff7ffb111f33000000075ff6ebff7c00013f232200000006fff6efbf7dff010f323300000007cff66f9f6cff310f2300000007dff7afff77ff113f000000073fb1edcf6e7f000000007fcf7e5ff3ff9121f3512200000007d7f7ebbf75ff113f33300000005fff6effd7fff213f3400000001fdf7efff5ffb111f3331111111140000000002f5ebd72f5e112f33000000035ab4adad5a5e112f31000000077ff3f7ff7000214f33300000007ebf7f7ff7b80113f300000007fef7f7ff3fe0111f5100000007efd7f7ff7bfc113f2513400000007bef6f7df7efb114f33200000007fff3f7bf7fff214f33200000007eff7f7fd7bff113f5100000000eff7f7ff6bff113f3333000000035ad6b5ad6b5e112f421300000007bff5fbef7800011f2223300000007f6f7fbff7de0114f5300000007f777fbff7df0114f234000000018ee7b8c77bdc300000007bde553de76a8022f00000005eb73daf53def000000007bde37bde77bd122f00000007bde57bde77bd100000006f7b5eb7b5ef7022f2221224400000003def7b9ef7bde012f00000007bde76bde77bd100000006f7b5eb7b5ef7022f000000077bd2f3bd6d7b000000007bde773de77bd122f100000004f7b5ea7b5ef7000000007bde77b5e77bd122f0000000739c6739c6739100000003def7b9cf7bde322f00000007bde77bce77bd100000003def7b9ef7bde022f00000006b5a56b5856b51000000077bd6f3bd6f7b022f3300000003dcf799ee3bce300000003bde77bde37bd122f41000000005ab6a9ed535630000000035277b9a17bd022f000000000f13cae70de70000000001de77bde75bd122f0000000007b5a37b5ed30000000000de77bde76bd122f0000000003d6f21d6f7b00000000006f7b9ef7b5e222f33311340000000001e77bde77bd112f40000000000d5b1e36ac830000000000e77bde77ad122f000000000006739c67391000000000037b9ef7bda222f000000000017b9ef7bdc20000000000077bde77bd122f000000050a61a14d3429015f443300000007faf7fdff7ee0113f321400000007fdf7e9ff7ffb211f3333300000003def7b9ef7bdc112f33331300000007f1f7febe7f80314f3100000007fcf7eeff7fe0211f333200000007fdf7feef7f7f113f3200000007e5f7fcbc7f97300000006b7f7d6fd7adf124f33000000003fd7feff73ff111f3300000003daf7bced7bde112f4432300000007fef6ff7f7fbf113f33300000007eff7fd7f7fbf014f33330000000007e7ff7f7b7f111f3300000003def6bd6f7b5e112f443531500000003edf77fbf6e00114f33300000007ff73ffbf7fdf113f2300000007ff77bfbf7fdf113f35212300000006ffb7fd9f6dff111f33300000007ff77ffb77fdf113f3333000000038ef3bd8779de112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 30 38 0x300000003ffd7feff0000111f455155000000057bd7efdf3000313f30000000773d667bd6f00100000003d6d7bdef7b00322f000000019cd79cce7bc03000000067ac6f73d6760122f000000077bd2b7bd6f58100000005ef53def73dec022f00000006f7956f7b5eb4000000003dec5bdef73dc222f22000000075bd677ad6f78100000003dec73def73dc222f2200000005eb51def53cec000000003ce979de75bdc222f2000000077bd6f5bd6b78100000003ded7bdef7bdc022f000000067bc6f63d6778100000005ef53def73dec022f220000000771d6f7386f78100000006f795ef7b5ef4022f000000029e57b90f3bdc2000000077bd6f7bd6f78022f1000000077ad6f7ad6f78100000003de57bdef3bdc022f1000000077bd6f7b56b78100000003ded7bde77bdc322f2200000003d6d7b5e97bd83000000077bd6e7bd6f70022f2000000077bd4f3bc6e78100000007bd877bde57bc022f000000007bd6f7bd6f78000000000ded7bdef6bdc322f000000001cd79cce79cc3000000001bc6f73d6578122f0000000000d7b96f7bcc2000000000053def73dec022f14000000000043bdef71d43000000000056b7bd6f50122f4000000000013ffff7ff8215f0000000236d15c246de0117f444300000007d9e3edf176c03000000077d47bfa75fc0123f31100000007ff63fffe7ff0314f333200000005ffe6feff7ffe213f3100000007ffe3fffe7ffe214f1100000003ffe3fffe3ffe314f3300000001dc67bcee3bde112f24333000000077df3ffdf7ec0111f3100000006abe355fd2afe1000000057ce2be7d5f3e223f3333100000005fff2fffe7fff213f14000000002bf355fd22fe1000000007cf2be7d573e223f31000000001ff2ffff7dff213f344000000000003efff7ffa211f00000003dce3bdee71de112f443500000007fbf5fffb7f80313f3500000003fef5fffe7fe0113f300000007ffb1ffff7ff8214f3200000007fff1f7ff7fff214f333311112400000006feb5f5bf2dfd011f3310000000566b4b35959ad300000000dfe46ff437fb223f3111120000000139c59ce64e73100000001afd4d7eb4bf5223f3333000000035ab5b5ad5bda112f3233352000000057cf2be7d5f3e0000000053fb69fdf4fef123f3200000007fff2ff7f7fff214f333300000002def6bd6f7bde112f24243300000006fef77fff3fe0113f21400000007fdf56fff7ffb211f33000000053ff77a7f7ff4000000007f4f77f696fff320f31100000006e3e25c7d5b8f000000003ff767fec4ffd324f333300000002daf53d6d7ade112f4433000000076ff7bfff5e00114f00000003dec7bdef6bde100000007bde73bde77bc022f13344000000037bd4b1bd6e58000000003def3b5ef79de222f200000003de67bdeb33de100000006f7b5af7b5ed7022f300000000f535aa7a1af5000000001def3bdef59de222f34114440000000000e7bdef73de012f00000005afe7a7fb5fdf117f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 38 49 0x500000006eff7ffbf6000311f211500000006ffd7fffb6000314f111200000006fff7ffbf6000011f500000006fff7ffb76000311f00000006fff7fffb6000314f500000006fff7ffbe6000311f5515500000000def7bdef4000312f00000006e992fd324000215f444334440000000356f7bdeb7000112f33343433000000039ef5b9ef7800112f44500000007def7fffb7c00313f34443000000039ef7bdcf7800112f444344100000007eff3fbff7e00214f34443000000018ef7b8cf7a00112f3311500000007f4f7ffbe7f00314f2100000007f5e7efff7f00211f3100000007f7f3fdff7f00214f5515500000004409122440900000000005b376edcb3700322f10000000077f6ffff7700213f300000003d6e7bdef7300112f435100000007f8f7efff7f80211f200000005fbf6ffff7f80213f3333300000003daf6bdef7b00112f34335200000007edf7fdff7f80014f31000000003df6ffff7bc0213f00000003dcf7bdef7bc0112f3551150000000376e7dfbf7000212f4100000007feb3ffff7fe0214f200000007fef3bfff7fe0214f200000007fef3fdff7fe0214f1200000007fef7ff9e7fe0314f3100000001fef3ffff5fe0214f33000000035eb7bdaf5bc0112f431000000077d77efff7000211f333200000007ff73fdff7ff0214f200000007ff37ffbf7ff0210f333000000035e77bdaf7bd0112f33130000000777b7fefe7000314f3100000007f7b3ffff7f00214f5112400000006feb7fdbf6de0311f3200000007fdb7efff7ff8211f32200000007fdb7ffbf7ff0014f35100000005ffb6fffb7ff8213f3330000000356b7adab7bd0112f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s15c6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 49 71 0x35100000002f7f7ffbf0000311f42100000003fdd7efff0000211f2512000000037df3efdf0000011f444345100000002fff7ffbb0000311f00000003d6d38deb0000112f33100000005f7f3ffff4000214f434552500000005fee7f77f0000011f333100000005fff3fffb4000214f4400000001d467bdea0000112f = true := by
  decide +kernel

theorem seed15 : checkOwnerSeed 36 15 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s15c1).app ((Cheap.HC.of s15c2).app ((Cheap.HC.of s15c3).app ((Cheap.HC.of s15c4).app ((Cheap.HC.of s15c5).app (Cheap.HC.of s15c6))))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,15),(2,35)]) (q := 11) (rest := [23, 13, 5, 7, 17, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s16c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 0 19 0x1141420000000ffbc7ff78ffef015f141111000000094a529424294a10000000ef7b5ef78def7023f100000006318463184631100000003def7bdec7bde023f2220000000fb9e3f73c7ee7015f41140000000738c6739c6720200000002d6b5ad6a5ac0323f00000006b5a56b5a56b0200000003deb7bdee7bd8123f21122300000007fef7f7fe3ffd012f11000000025294a5084a52100000007bde77bde77bd023f000000056b52d6b42d6b000000003def7bde67bde123f0000000139c6739c4739200000001def7bdee5bde323f112222000000068eb2d1d65a3a015f42114300000003fef4ffde9ffb015f4423511400000001fbf5ff7e9fef014f2300000000d6b5ad2a5ad63000000016b52d6b48d6b022f1333200000000bf65fb2ed97e012f1111100000000def7bde66bde3000000007bd6f7b4ef7b123f000000006b52d6b0ad6b100000000d6b5ad6a4ad63000000007394e738ce73033f2200000000ff177fe2effc015f000000005ef7bdee70003000000001de77bdef400123f000000005ff7fffef7ff116f000000003ff7fffefbff115f000000001ce339ce719c2000000000f73def6bdef022f10000000006318c4218c61000000001de77bdef5bd022f000000000394e738cc730000000000ef7bdee78de322f0000000009714b8a5c521000000001f83fc1ee0ff022f0000000003d79ffcfee42000000000fd2fed6f6bc022f122424000000000be7df7efaf7012f000000000f53ced6ace70000000000ef7bdee78de323f34000000000037f7fefedb211f000000000fd7bf7efcfb114f000000000421084210000000000000356f7bcef70122f000000000777fffeff7f110f000000000394e738ce3000000000001c77bdef7bc123f0000000002b5ad6a5a9600000000001e76bdef7bd223f0000000001e773def7bd10000000003d6f7bcef3b023f1110000000001e77bdef6bd10000000003b5ef7adeb7023f0000000003d7e5fafcbf015f3440000000001b777feffdf211f320000000001f7fedeffdf114f3440000000001b7f7feff9f211f30000000001e77bdef79d113f0000000000f7fffeffef115f3000000000077dffefff7112f22000000000007fffefffe115f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s16c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 19 33 0x22240000000e7394e728ce7310000000bdef6bdee7bde023f00000000d6b4ad6a5ad60000000017bd6f7bccf7b123f4300000003ff767feecffd015f222333133400000007bde77bdef780112f0000000ce7314e729ce0000000007bda77bdef7b8122f00000007bde37bdef7bd20000000def735ef6bdef022f0000000d6b5256b4ad6b000000007bda75bded7bd222f0000000a5693152a49ce300000007bde773def7bd122f10000000d6b5256b4ad6b000000007bde77b9ef7bd122f00000007bde77bdaf7bd20000000ef7b56f7adef7022f00000002de51256e28d2300000003bde77bdeb7bd222f333311144400000000b5e77bdae7bd212f3311444000000003de77bdef3bd212f440000000001f75ffeffd7211f440000000000f75ffeffe7211f0000000dadb353baabcf111f0000000529421294a52910000000bdef7bdee7bde023f2221100000001294252948529100000000f7b5cf7adef7023f1200000002fff65ffecbff015f2300000007fff7effeffdf010f42211113330000000ebbe7d77cfaef015f423323200000007ff37f9fecffe012f0000000529425094a52910000000bdef7bdee7bde023f5500000009ffd7fefec000112f2220000000ffff7defeffff214f22230000000def73def6bdef013f441210000000529424214a52920000000ad6b5ad6a5ad6023f11133340000000007d7bf7efd7b114f2000000075bf6eb7edd6f015f25130000000efbf7dfbefd80012f551340000000efbd7dfbefdf4112f22320000000ffdf7ffbcfff7114f1220000000631846318c63110000000b5ad6b5ac6b5a023f444241142220000000aeef75ddeebbb015f4440000000f7bd6f7acef7800000000bded7bdee7bdc123f1112220000000edf57dbeafb7d015f5100000007bff7fef60000311f5511500000007afd7bf76f800213f330000000f45f22fd07e8b000000009fac75676b3f5222f522230000000f7ef5fbf6efdf013f0000000ccd666b12599a1000000077fb3fdd6eeff022f33340000000001f7bff6febf111f300000007bde77bd6f7bd113f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s16c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 33 46 0x40000000711c6739ce40020000000bd6f7bdee7800123f000000018c2318c6300010000000ed7b5ef7adc00023f0000000695a56b5ad40020000000bdee7bdee7800123f110000000bdef7bcee780010000000dcf73def6bc00023f0000000cc731ce729c0000000000bdef7bde67800323f10000000f97a7f2f4fc00015f200000001e1d63c3ac60020000000f6eb7edd6fc00025f00000003d6f7bdee0000300000007b5e77bde0000223f44100000007b1e77bdef70020000000f73d6f7bcef00023f0000000bd4f7bdee7b00300000007b5e77bdef700023f111111111000000007394e738ce00000000001b5e77bded700223f10000000056f7bdee730030000000035e77bdef700223f00000001e1d63c3ac700215f44100000004a1214a52948000000000f7b56f7bcef00123f11110000000f7bd6f7acef0010000000bdaf7bdee7b80023f4000000003bd6f7bceb001000000001af7bdee7b80323f00000006eb76dd6edb80015f400000009cc739ce639c0000000007bd677bdef780123f0000000bdcb7bdee7bc030000000ef5b5ef7adec0023f10000000b58d6b5ac6b40000000007bde77b9ef780123f100000004a5214a52948010000000bdcf7bde67bc0323f10000000efd37dfa6fbc0015f44420000000bde77bdee7bc010000000dee73def6bde0023f000000039cc739ce738010000000e7294e738ce60023f11220000000ffcf7effe7fe0012f111111144111410000000004e77bdef720213f000000061a52c34a58602000000065c14cb829960025f0000000d6b52d6b48000100000005bd677bdec000223f20000000485214a52940010000000bde77bdee7800323f000000094a5094a42940100000007bd657bdef7b0223f0000000def739ef6bde010000000bde77bdee7bd0023f21220000000dff779feef7f0115f0000000def73daf6bde0100000007bd677bdef7b0023f00000006b5256b5ad6b000000000def73de76bde0123f0000000b5a56b5ac6b50000000007bd677bcef7b0223f00000007bd677bd6f7b020000000def73def6bde0123f000000002f73def6b9e01000000003d677bdef3b0223f30000000cdf759b66fbe0016f244200000005ad225ad6b5a820000000ef7b4ef7adef0123f0000000ef7b5af7adef010000000bdeb7bdee7bd8023f1121000000000c2318c6318800000000077b5ef7ad6f0123f33000000055fb6abf6d578015f251111121340000000def43def6b400013f131000000018c431846318c20000000eb795ef5adef4023f2200000007efd7bf7efdf8114f2130000000fbfe7fefed800011f3223120000000dffe7ff5efbfe112f32300000007bde77bdef7bc113f00000007bce37bdef7a020000000dee73def6bde0123f3000000039ce339ce739c00000000def73dcf6bdef123f000000003de37bdef7bd2000000006f73def6b5ef123f330000000ffef3bdfef7dd016f2220000000c631046308c63100000007bde57bdef7bd222f120000000ce731ce729ce7000000007bde57bdaf7bd222f3330000000e29714b8a5c521000000098bc45e62f317022f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s16c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,16),(2,35)] 0 46 71 0x1500000005ffe7ff7e0000012f51500000007f777bffc0000012f2111125100000007f7f7bffc0000012f00000005f7a5bef40000215f211200000003ffd6fffa8000215f11120000000ddf77fbeec000215f44114400000006b5a56b52c00010000000adef7bde66000323f0000000ef9b7df36e000015f155110000000f37e5ffeef000012f000000071e52f3ca500020000000b71756e2ea000025f11111110000000ba5a57cb4a80020000000bbac57758a800025f = true := by
  decide +kernel

theorem seed16 : checkOwnerSeed 36 16 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s16c1).app ((Cheap.HC.of s16c2).app ((Cheap.HC.of s16c3).app (Cheap.HC.of s16c4))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,16),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
theorem s17c1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 0 16 0x100000007bde77bdc7780000000003dcf7bded7bc0123f1000000025214a5294a50200000005ad635ad435a0023f100000007bde77bdc77bc000000003dee7bded7bde123f100000006b5a56b5856b5000000003def5bded7bde123f00000003def73ded7bde100000007bde77bdc77bd023f100000006b5a56b5856b5000000003def7bdcd7bde123f1553551111111242222000000025294a5214a521000000014a5294a5294a023f100000000def7bded6bde1000000007bd6f7bd6f7b023f233000000000037fefd5ffb011f2200000003fc217f852ff0015f000000034ad6b5ad2a00300000001ef73def5bc00123f00000000e331ce719c801000000037bd6f7bdaf00023f000000035ad6b5ad2b40000000001ee73def5bde0123f111211522000000037ff3ffddbeff012f00000000e731ce619ce7100000003def7bded3bde023f11233200000003ea51fd493fa9015f22222400000001dfb77efddbf7014f000000019ce739cc539c000000000f7b5ef59def7123f000000011855ba18c2ed100000000fbe37ed5df5b026f3100000000fbf77ffdef80114f221400000000ff76effdefbf211f314440000000007f3ff7def7d111f3000000007bd6f7bdef7b013f000000001de77bdcf4001000000005ef7bded7000022f000000004e739ce530000000000002de77bdcf600122f4251111440000000014a5294852940000000005ac6b5ad635a222f000000007394e739c6730000000003de67bdcf7bd122f22211144000000003de77bdcf7bd112f0000000025210a5094a51000000005ef7bded73de022f12000000007ff7bfbdf7ff114f000000003de77bd4f7bd1000000006f73def5b5ef022f1333320000000040820410208100000000007643b21d10e122f000000000e739ce539ce0000000003bd6f7bdeb7b123f13241000000001bf67fedfdff111f3000000000bd7af1cbd7a10000000017e7dfbd7cfd023f34410000000003f77fedfd7f111f3000000001294a529485210000000009425294a529023f0000000005a56b58d60010000000003d6f7bdee00223f2000000000ad4b5ad6a5a20000000007b5ef79def7123f000000000bd6e7bdee7b20000000007b5ef79def7123f22000000000fd7fefdf6ff012f130000000000b5ef79dee71000000000073def5bcef023f0000000007d5eefdbeaf016f340000000007c7fffdff7c214f414000000000776effdff3f211f33130000000003d6f7bdef7b113f220000000003f7bffdffaf112f111440000000000f7bded7bc0112f4414114000000000156b7bdef50212f0000000001d4f7bdef5b20000000000f5bded7bde122f1000000000037ad8d1bde10000000001d6c7bdef4b222f0000000000f7bded6bde10000000001d6f7bdef5b022f11000000000037bd8d1b9e10000000001d6f7bdeb1b222f10000000000253da952963000000000056e7bdef53222f000000000037bded7bda1000000000016f7bdef5b022f3000000000075effdef92111f221100000000002788cd51c03000000000016f7b5ed7b122f3000000000037effdf9bb111f2000000000007fffdfffd115f2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s17c2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 16 31 0x222222333000000118c6318c4318c00000000a5294a5294a52123f2222222230000001def73def5bdef013f20000000318c6218c631820000001ef7a5ef79def6123f20000001f7fe7effdfdff015f551150000000f7bd6f7bc0000013f4400000019ce7394e5380000000000f5bd6f7bdec00123f00000018c6318461180000000000f73d6f7bdef00123f111111100000003def7b5ed7bde0000000077bd6f7bd6f7b123f1123341340000000003d6f7bdef7b113f330000000e93f1d27d3a4f015f51550000000dfbf7ebdc0000313f2244000000000007fbfd7fee111f0000000fff77fbfddffe012f4200000000def7bded6bde1000000007bd6f5bdef7b022f00000017ffb7fdfdefff012f2222222230000001def73def5bdef013f4511500000017efd7bf7c0000114f0000000f73d6f73def0020000001ef7b5ef79de00123f0000001ef6b5ef79dee010000001bdef7bd6d7bc0023f0000001ef7b4ef79def710000000f7bd6f73def7b023f0000001ef7b5ee79def710000001def73de75bdef023f0000000d6b52d635ad6b20000001ef7b5ef39def7123f00000002f7b5ef799ef7100000001ef73de75bdef023f000000004a529425214a30000000077b5ef79d6f7123f340000000003f7bf7dffaf212f4000000000077ff7dffe7115f00000007f6f6fe3db7b7016f2322222220000000f7bd6f7bdef7b013f510000001f3ff3ffddf800112f11100000017bde773dcf7bd10000000f7bd6f79def7b023f1122220000001facf7f59dfeb3015f40000001ad6b4ad695ad610000000f7bd6f7adef7b223f0000000421004200842100000001bdef73ded7bde123f2320000001dfff67fedffb3016f550000000ff7f7bff40000211f100000013def6bde500003000000077bd6f7b50000222f51150000001af7f7bfb58000311f10000000f6bd6d7b5ee0020000001def73def5bc00022f5500000014e653ca75290010000000b73d6f5b5ef00222f00000015ad635ad4b58000000000b79d6f5b5ef40222f40000000b4a75b5a53ad0300000014aa525a552d201000000037b54f1b5ee70232f5200000016b5a56b50d6b000000000e7b96f735ef78222f11220000000f7ad6f5b56f7b20000001bdef7bde57bde022f00000015ad635ad4b5ad00000000f7bd6e6b5ef73222f00000011c4f728607b9430000000f7bd6f735ef7b222f0000000d7bd6f6a5ef7b20000001bdef7bde57bde022f120000001ce731ce719ce700000000f7bd2f7b1ed7b222f0000000f7bd6d7b4ef6b200000007bde77bd4f7bd022f5000000036bd6f7b5af7b200000001ef73def5bdef022f0000000016b5ad615ad60000000003bd6f7b5eb7b222f1000000001ea788c551c43000000001bd6f7a5ed7b222f000000000bd2f7b5ec7b20000000007b5ef71def7022f33130000000003f2ffd5febf011f300000003e537e860b8bd111f4150000001bffd7fef98000012f4150000001fbff5ffe9f800012f000000094a1294a1294830000001ef7b5ef79def0023f21000000094a5214a1294a30000001ef7b56f79def7123f11000000094a5294a1294a00000001ef7b5ef71def7123f1123200000009bf9537f1a6fe015f415550000000dfbf7efdc8000314f51311113000000018c6318c43000000000006a5a56b58d600123f10000000a529425284a52300000007bde77bdcf7bd123f110000000739c67398e73910000000ef7b5ef78def7023f1000000004a5294a4214a3000000003de77bdcf7bd023f300000009efd73df8e7bf015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s17c3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 31 39 0x20000000f9f367cf9f00000000001db997cfddb800324f30000001ef7b5eb79def0100000017bda77bdcf7b8023f3000000031886310c631830000001ef7b5ef79def0123f330000000fb7b7f97dbdf8016f200000016b5856b58d60000000001bd6d7bded7b00323f15140000001effd7fbfd7fec011f113411440000000001846318c63010000000002d6b5ad6b58023f410000000001d77ff9ffdc012f0000001fd7c7faf9ff5c015f2150000001fbfe5ffedf800012f2111000000001de77bdcf5bc1000000000f63def5bdee023f10000000001635ad4b58c10000000000e7bded7bde023f0000001f37e7e6fdfcde015f20000000e7390e731ce7320000001def73def5bdef123f0000000000b1ad695ad60000000000173def5bdcf123f0000001ca7a245e53d1210000001afc53ffd5e2df026f2222110000001294a52148529410000000f7bd4f7bdef7b023f11000000094a509425294a20000001ef7b5ef79def7123f000000094a5094a1294a20000001ef7b5ef79def7023f133330000000f8bd5f179be2f015f22331314240000000f7bd6f7bdef7b113f0000001294a42948529400000000f7bd6f5bdef7b123f3333314440000000f7bd6f73def7b213f0000000006308c6118c60000000000bd6f7bdee7b123f20000000fffd6f57dfef7016f5300000017fbf77fed0000111f222220000000c621046318c60200000018c6310c6118c030000000b5ad635ad6b40033f110000001ce7314e719ce7000000017bde75bdcf7bd123f00000017bde773dcf7bd10000000f7bd677bdef7b023f1133511112220000000c631046118c6320000000318c6318c631810000000529425294a529033f11111110000000001f77ff9ffdf012f300000012a6f254dd4a9b015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s17c4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 39 47 0x4150000001bbfd7fefd8000012f150000001faff5ffedf800112f100000017bdc77bdcf00010000000f3bd6f7bde800023f1111100000017bde77bd8f00010000001eb7b5ef79d800023f151500000000bfb7fdf5e800012f0000000badd575b9a800015f1000000179de77bdcf40000000001bdcf7bded7800123f0000000d4b52d6b5ac0000000001bde77bded7800123f1110000000e5394e729cc0020000001bdef7bded7800023f10000001bdd777badec00015f4440000001deb73def5bc0010000000f6bd6f7bdee00023f0000000e6294e739ce0020000001dee73def5bc00123f0000000e6394e739ce0000000001def73de75bc00123f0000000729c6739ce60000000001def73ded5bc00123f0000001def73def1bc0010000001ee7b5ef79de00023f000000006394e739ce00200000001ef73def59c00123f000000006f73def5b4001000000006bd6f7bde600223f000000030855ba18c20010000000a62f7e5511600026f4151111110000000c4310c6318c0010000001ad6b5ad695800023f11521112140000000c6310c6318c00100000019c6739ce53900323f10000001ef7b1ef79de0010000001de773def5bd00023f11110000001bd6f7bd6d7b0030000001ef7b5ef79de00123f11510000000ff3f7dffcff00012f00000006f7b5ef795e00100000003d6f7bded7b00323f00000000f7b5ef79ce0010000000073d6f7bdef00023f0000000014a52948520010000000073d6f7bde700223f00000019d2633a4c6700015f20000001bdad7bded7b8030000000f7bd6f7bdef00122f112000000005af7bded73803000000007bd6f7bde700122f0000000a89544aa055002000000137b93dcdce680022f442111110000000e7194e739ce40000000017bde77b5cf780123f10000000318c63188630010000001ef5b5ef79dec0023f0000000d6952d6b4ad40200000007bde77bdcf780023f1000000007194e739ce40000000001cc739ce519c0323f100000006f9d4df389bc0015f41110000001bdef7bdad7bc010000000f7ad6f7bdef60023f2100000000f6b5ef79dee0000000001def7bded5bc0123f00000017fcf2ff9d5fe0015f4150000001f7f73ffddf000012f10000000521425294a500100000018c6318c611800000000013946739cc7300333f1211111140000001dee73def5bde0113f11220000001ffe77f7fdbff0012f15220000001dff67ff7dfbf0012f0000001def73ded5bde0100000017bd677bdcf7b0023f11111000000001b777fedfdf0011f000000000f73def5bce01000000000735ef79def0023f411000000000137f7fcffd0011f10000001e3277c64df8c0015f = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem s17c5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 5 [(3,17),(2,35)] 0 47 71 0x42440000000dfbf7efdc0000214f5511500000013def7bded0000312f41555500000015dbf7efdd0000313f00000016b5a56b58000000000000773d6f7bd0000222f1111200000017bff7fefd0000311f4500000017fff7ffec0000314f555500000015fbf7efd50000313f0000001297d4bea50000212f150000001bf7f7fefd8000014f41140000000addb376e98000200000019f3e7cf990000123f0000001be7d73ef98000012f14111400000019fee73fddc000015f41144510000001edff6fff5e000012f10000001eefb3ddf56000015f424515550000001f3ef5fbf5e000113f25211220000001b5ef7bded7000012f12222520000001e7df3f7edd000013f20000001f7ff5fffcf000314f2515520000001f7ef5f3f5e000113f1242515550000001f7ef5fbe5e000113f5511000000017bf7efddb000313f0000000035a56b58d0000000000017bd6f7bdc000122f0000000c3661b30d9000212f = true := by
  decide +kernel

theorem seed17 : checkOwnerSeed 36 17 = true := by
  have h := Cheap.node_cover ((Cheap.HC.of s17c1).app ((Cheap.HC.of s17c2).app ((Cheap.HC.of s17c3).app ((Cheap.HC.of s17c4).app (Cheap.HC.of s17c5)))))
    (Cheap.CC.zero (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 5) (st := [(3,17),(2,35)]) (q := 17) (rest := [23, 11, 13, 5, 7, 19, 29, 31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R2.H2 := by
  intro i hi h
  interval_cases i
  · exact A325480Modular.seed11
  · exact A325480Modular.seed12
  · exact A325480Modular.seed13
  · exact A325480Modular.seed14
  · exact A325480Modular.seed15
  · exact A325480Modular.seed16
  · exact A325480Modular.seed17
