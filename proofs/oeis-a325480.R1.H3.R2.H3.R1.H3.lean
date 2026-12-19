import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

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
abbrev top36 : Free.Cover 36 (Cert.seedSt 36 36) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 0 3 0x1000000000027efdffffa114f00000000000154c0ae601000000000026a33f519a023f1000000000027fdf7fffa113f0000000000028f4447a2100000000002570bab858023f21000000000027fff7fdfa113f111000000000027ff5ffeea114f111000000000007dfdffbf8114f000000000027e5fe7cf8011f1000000000006ffeffffc114f1110000000000073feff7fc114f1000000000007f7effffc114f100000000000096104b081000000000007696fb4b4023f2110000000000010000800020000000000067dff3efc023f000000000006777fbffc011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,36),(2,35)] 0 0 31 0x12000000000067bffdffe6011f113111113000000000000100080043000000000006c07643b2200000000006007003800031f1111122000000000063ffdffef6011f12113000000000066fbf7dfb6011f112000000000067bffdffe6011f111000000000001140880442000000000066ebf75fb2021f12121000000000047defef7f6011f1311130000000000448264112020000000000227993cc96021f13311000000000065fbefdf76011f0000000000610f0878022000000000006f0f787b4021f000000000046fa77d396200000000002105882c40021f21000000000067bffdffe6011f1000000000007cd7e6bf0200000000000032819404021f = true := by decide +kernel
  have h3 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,36),(2,35)] 0 31 71 0x11000000000027fdffeff0011f114000000000047fbff7fe4010f11000000000063ffdffef6011f133000000000044f227913420000000000220dd06e82021f130000000000677ffbffd6011f = true := by decide +kernel
  have h4 : Free.Cover 36 ([(23,3),(3,36),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h2)).app ((Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (st := [(23,3),(3,36),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h5 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,36),(2,35)]) (mask := 0) (j := 3) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h4
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 4 6 0x111000000000147fefbffd0114f1111000000000004480a640410000000001e227f513da023f000000000167efbfffde100000000008000400000023f00000000016030b018d81000000000087ce4fe706023f20000000000223b111d8810000000001c5c4eae254023f1110000000001e77effedde114f0000000001676efbfdde011f11111000000000066be6fdfcc100000000000100802000024f110000000000e7f77dffee114f0000000000a7ffcfffee100000000004000200000023f0000000000a7ffddffee100000000004000200000023f10000000000e7ff7fff6e114f1000000000007ff7fffec114f0000000000e7b7edff6c011f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 6 7 0x10000000003e6fdffffbe114f0000000003e7b9ffff3e100000000000006000080024f10000000003e7fdefffbe114f0000000002004000010010000000001e7bff7febe020f000000000061ca34a51a100000000038635cb1aa4023f10000000003e7fdfffebe114f1110000000001e5fdffbf9e114f111000000000027ddfffbba114f0000000003e6bfe7be9a011f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 7 8 0x4210842100020000000001c6f7bdef40121f10000000000000200004020000000007a7f9ffff38124f10000000004002680045020000000003e5d97fbb2e124f00000000008401084210200000000024294a5294a10000000005214a529424031f130000000005a112c089681000000000246ed2b7614023f10000000007e7fbfeff7e114f10000000007e7fbffdf7e114f10000000007e7fbfff77e114f1111000000000067fbefff6c114f20000000005a5dfeed76a011f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 8 9 0x1000000000fc7f7fffefc114f411111000000000080001000022000000000763d6effadc124f411111130000000006a5a56b5ad6100000000010042108420021f000000000be7fddffefe100000000040002000000023f22211230000000007a5ef7bdef6111f521000000000bc445e222f01000000000022b81d5c0e023f410000000001e7f8ffbc7e1000000000a0005000280023f1110000000001a7f7f7fede114f2000000000fc3f7db3edc011f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 9 10 0x400801000002000000000be77feffc00120f000000000c04020201002000000000163a0b9d05c100000000128059442ca2033f00000000158458c22d601000000000a63a53dd09e023f510000000005409224495210000000012a7695bb4ac023f11000000000180008000602000000001e63ff3dfd9e023f510000000017e7fbfdfdfe113f510000000017e7fbfefdfe113f0000000008401108002020000000015a7eeb7bdd6100000000020000400008034f0000000018c6318c61182000000000721ce738ce6121f000000000100182201043000000001ee7e7ddf4fa124f1111130000000001a7eeb7fdd6114f1000000000067effffdf6114f000000000fe7f93ca5d6011f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 10 11 0x20048003000000002fe7fdffb200220f1000000003f67dffffbf0114f111000000003fa5dff7fbfe114f0000000008010400801020000000037c6f3df7bee100000000002000200000030f11000000000ca30259832c1000000003344b9a658d2023f2123000000000040002000102000000003ea7ff5bfbac023f311000000000027dfeffbf8114f000000002f65f37ffbfa011f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 11 12 0x20a0040003000000003fe5f5ffb000220f000000000002004000002000000006fe5ffbff600120f000000005ae7bdef7380300000000210042108400121f41000000000002400801003000000006de5bfb7f6c0120f111000000001140022800442000000006e87add7f5b8124f111000000007fe4bfffd7fe114f1000000007fe73ffff7fe114f21110000000008204418220c1000000005747aba7d5d2023f21113000000000404020201002000000005a216918b68c100000000218090c44062033f0000000052202818148c1000000002dc7d6e7e372023f1000000007fe7bfffd7fe114f111000000003fa7bff7f3fe114f111000000000fe7bdfff6be114f2220000000029c56affd2aa011f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 12 14 0x1b7e7feffdf00300000000400001000000220f100000001ff66ffffdff0114f00000000004000080000200000001ffa6fbf7dffe100000000000100000000034f411300000001fde6ffbf9ff6114f3000000000fe6ffffdefe114f30000000000e6ffffdfee114f00000001f767fbff9eee011f0000000084210842008020000000079c6f7bdef40121f11100000000ffa75fffebf8114f100000000ffe57fffeffe114f551100000000bde3cefdef7e100000000020001000080023f22000000009000480024001000000006be7b5ffcafe023f0000000011418888c454100000000eea677572baa023f1310000000000e67fffcfee114f00000000fda5eddfefee011f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 14 15 0x8000020300003000000036fe7fdfcbe00220f1000000018000300006003000000027ee5cfffb9e0124f00000002108421080210200000001ef23def7bde8121f00000000004200080000300000003ffa4fff7bffe124f00000002004000010020200000001ffa7f7febfde020f00000002ffe77fbfbffe100000001000080000000023f100000003ffe5fffebffe114f111000000003fa5fff7bbfe114f33000000000007fdffbff4110f00000003eea6f7bebbfc011f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 15 16 0x5bfe7feff4000300000000400001000000120f00000001022044080000200000006edc7bbf77e00120f4510000000080a1020040003000000055d46fcff3fc0220f100000007fee3ffff7fe0114f00000002000100000000200000005ffe67fff7ffe123f43300000000040084100200200000006fbc76bef7dee120f51112200000002004100000010300000005a306d18b68c410000000054802a441522033f100000003ffe3ffff3ffe114f2200000005ece76fdf3efa011f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 16 17 0x300600c00800020000000cef87f3fe7e00120f0000000fb7e7fefedf00300000000400001002000220f240000000000400800000020000000dfda7f7feffc0120f0000000fffe77ffefffe114f0000000bffe5bffefffe100000004000200000000023f210000000b7fe59ff6dffa100000000800040082004023f4220000000dffa7f7feffde110f00000000004000080000200000003ffa7fff6bffe124f220000000fe1e717febff2011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 17 18 0x201400030000001f7fe7fdfcb000220f0000001402805008010020000000bf567aff5fe00120f0000001fffe7bffdfffe114f00000017ffe3effdfffe100000008000400000000023f0000001bff67e7fdffbe100000004008010000040020f00000017ffe3fbfdfffe100000008000400000000023f0000000080004000200020000000035a018d00d6810000001f4a47a52dd296033f43130000001bff67efddffbe110f34300000000ff67effdefbe110f223000000000080400801402000000000067aff5feae120f0000001f77e7a1ddecee011f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 18 19 0x500000008030060080000200000027bce79ff3f800120f250000003ffec7fffbffe0114f0000000a0140000100a0200000035fea757faff5e100000000000028000000030f1130000000048200900012030000003fb5c7f6abfed6124f5300000008050020100080200000007fae75feafd7e120f100000003ffc7fffbbffe114f223330000000000e7dffbff5e110f30000000000004008018020000000000e79ff3fe6e120f220000003faee77feabd44011f = true := by decide +kernel
  have h19 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,36),(2,35)] 1 1833309610328064 0x68362a81640000 = true := by decide +kernel
  have h20 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,36),(2,35)] 1833309610328064 := Cheap.CC.cast (Cheap.CC.of h19) (by decide)
  have h21 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,36),(2,35)] 1833309610328064 0 45 0x500a014020040030000002fe5e6bfd7fa00120f0000001002004000010020000006ff5e7bff7fe00120f0000004210842100420030000003deb63def7bd80121f10000007fff27fff7fff0114f000000300600c010030020000004ff9e33fe7fcfe120f3000000310620c410830020000004ef9c63be77cee120f4224113333000000480124009200481000000163ec31f658fb2023f440000006dfda7a7f6fede100000000024048010120020f0000000100200000801010000007effc7fbf77fee020f430000005fffe7fdf7fffa113f0000006ffde7bef7fefe100000010020040000100020f0000001002004000010020000006ffde7bf77fefe120f0000001002004000010020000006ffde7bfb7fefe120f0000001002004000010020000006ffde7bfd7fefe120f0000000001400020000430000000ffea7ffd6fffa124f100000007ffa7fff77ffe114f223000000007fa7fff7f7fe114f222231110000000003a7fef5ff9e114f22222 = true := by decide +kernel
  have h22 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,36),(2,35)] 1833309610328064 45 71 0x80000200000030000003f7fe7fdf00000220f30000000002004000000020000006ffde7bff60000120f000000008000020000003000000777fe7fdf70000220f30000000080000200400030000007f3fe7fdf7b800220f0000007f9fe7fef7dc00300000000000001002000200000000400000000000030f = true := by decide +kernel
  have h23 : Free.Cover 36 ([(23,19),(3,36),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h21)).app ((Cheap.HC.of h22))) h20
  have h24 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,36),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h23
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 20 21 0x3000000200400800000002000000defbe77fefe000120f000000000000020040003000000ff7fe7fdefb000220f000000200400800000002000000dfbbe77feff800120f4413000000dffae77feffde0110f43000000100600c00802002000000cff9673fe7fcf0120f23000000dfbbe776efddfa100000020440081002004020f433000000040480100200402000000dbfb676fcdfdbe120f2222000000ee3e65f7cffb3c011f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 21 22 0x1402805008000002000000afd7e2ff5e0000120f000001ff3fe7fedfd000300000000400001002000220f000000480901200404002000001b7d6e6dfdbf800120f443000000400201400801003000001aff5c6bfd7fafc120f4513000001bffee3ffdefffa114f1000001bbf766afddfbbe100000044088100020440020f4000001bff7e6fbdffbfe100000000080100000400020f4430000001ff7e6ffddfbfe110f222000001ef5fc3bbddfef2011f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 22 23 0x8000020000003000001ff7fe7fd800000220f34220000020010020000280020000017faf65febfd7f0120f44430000004000030020080020000033fe7e4bf9ff3fe120f10000008410820002084020000037bef65e7bdf7be120f0000008010020000080020000037fefe5fdbff7fe120f4420000000000030020080020000003fe7e4ff9bf3fe120f0000000010020000080020000000fefe5ffbef7fe120f222233000000001de7ffbffdf6114f000001feff67b5ba85fe011f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 23 24 0x1002004000000002000004ffdfe3ff400000120f0000057fbfe7fe700000300000200400001000000220f3000004208000020040003000003dd7fe7fd7f8000220f000005ff9fe7fe7fdc00300000200400001002000220f233000001042080000210002000006fbdf63ef7defbc120f20000000060040100300420000003f9fe3fe7bcff8120f233000000000204400801022000000001de3bf77eafc120f3330000000007e3ff7fef7c110f20000056ddfe7ef7bdb7a011f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 24 25 0x2004000000000002000005ffbfe7fe000000120f3500000280500000402000200000d7eafe5febfc000120f000008421084200842003000007bdeb63def7bd80121f400000001010004010020300000a0a00402804a0942000005f4be87d2fa5f48130f00000240480100000404200000dbfb7e4fedfdbfa100000000000000202000030f443300000dffbfe7deffdffa110f00000300200400003006200000cff9fe3fa7fcff8100000000400000800000030f433000000ffbfe7feefdffa110f231000000002004000030062000000001fe3fe7fc7f8120f000007fafbc5daef77fe011f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 25 26 0x44000019ff7fe7fdc00000210f2000004008000000000003000008010020040080002000013fa7fc7f9ff0000130f00000400800000004000300001bfd7fe7fdff8000120f22300001bff7f67fdffbff0110f243300001b7f6fe57dbfb7f6100000480900200000800020f443300001bff7fe7f5ffbff6110f553200000bff7fe7fcffbff6110f22200001df1ff2774fbcffe011f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 26 27 0x5008000020000003000032ff7fe7f9000000220f000008010020000000002000037deffc7fbfc0000120f224433000037feffc7fbff7fec110f3000008090120200480802000037f6fec5dbfb7f6e120f3200000c0180200200c0003000033fe7fc7f1ff3fe6120f433000003fe7fc7f8ff3fe6100000c0080200200c000020f22222000037cfff45f2ff4ff8011f = true := by decide +kernel
  have h32 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,36),(2,35)] 1 8995831162755596140 0x7cd79cc7d36fbf6c0 = true := by decide +kernel
  have h33 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,36),(2,35)] 8995831162755596140 := Cheap.CC.cast (Cheap.CC.of h32) (by decide)
  have h34 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,36),(2,35)] 8995831162755596140 0 71 0x4208000020000003000079df7fe7f5c00000220f00001002004000000000200006efdffa7f7e00000120f00000c108002020000003000073cf7fe5f5fc0000220f00007df7bfe7f6ff0000300000200400001000000220f0000300600c010030000300004ff9bf27e7fcf800120f00007dff9fe7f6ffdc00300000200400001002000220f00001002004000010000200006ffdfda7f7feffc0120f00000400800202404000300001082104000010820200006b7d6ea5f5beb7c0130f3300001002004000000000200006ffdff87f7feffdc120f00001202404001012024200006dfdbfa7d6fedfda120f330000100a004020040080200002ff5fea7d3faff5e100000000010000000000030f4333000007fdffa7f77effde110f000000020040100300602000000f9ff27e7ecff9e100000004008000000000030f500000002004040090120200000001fda7b7f6bede120f2233000000000007f7feffdc110f = true := by decide +kernel
  have h35 : Free.Cover 36 ([(23,27),(3,36),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h34)) h33
  have h36 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,36),(2,35)]) (mask := 0) (j := 27) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h35
  have h37 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 28 29 0xddffbfe7ec000000300000200400000000000220f00000c1080020a00000030000f3af7fe5e5f80000220f0000200000800002000020000dffbff67effd8000120f0000202404808012000020000dfdbbb676fedf800120f0000000000000820000030000304608c10003044020000cfb9f526e7dcfb80130f300000004008000020000200001ffbff67edfdffbe120f2333300000003ff67effd7fbe110f222113000000000007effbfdfa114f0000dfbbbde7edef6f5a011f = true := by decide +kernel
  have h38 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 29 30 0x801000000000020001bff7fee7d8000000120f00004088110200000000200019f77eee5dc000000120f2240000500801400805008020001aff5fca7d7faff40120f30001ff7effe79ffdfbfe100000081000000020000024f400000008010000040080200003ff7fee7d7fbff7e120f22222200019f7ff9e7977e7fc6011f = true := by decide +kernel
  have h39 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 30 31 0x42080002200000030003fadf7fe79de00000220f300008000020000080000200037fe7fde7bff70000120f00008010020000080000200037fef7de7bff7f000120f30000042080002200480030003fbdf77e79dff3700220f300037feffde5bff7fefe100008010020000000100020f432200003bef7de7b9f7bef6100000410800000080100020f3332000000effde7bfe7fefe110f40000000002000008010020000000ffde7bff5fefe120f2000000007fe7bffff7fe114f333000000001de7bff7fcfe110f31111111000000000066b7efd6ec114f21000000000007bffff7fc114f0003fef777e5bbede5e8011f = true := by decide +kernel
  have h40 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 31 32 0x1002004000000000020006fddffbe77fc00000120f20001002805002014020020006bfd7eae75febfc00120f0001002000000010020020006ffdffbe77feffd80120f2530001002404800002024020006dfdbfa676fedfda0120f20000003006004018030020000000ff9e73fe3fcfe120f33300000001fbe77fefddfe110f3113333000000003de77bdef3bc111f210000000001e77fffefde114f0007fdffeae77bfbdb5e011f = true := by decide +kernel
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 32 33 0x223000240400900200400002000dbfb7b6e6dfdbf800120f24000008400820002084102000037bef7c6fbdf7bee120f000000180002000060003000001e7ffe4ffdf9ffe124f23100000017ffe6fffddffe114f100000000ffe6ffffcffe114f210000000001e6ffffdfde114f10000000000e6ffffdfee114f000ffbff9fe6fbd5ef8e011f = true := by decide +kernel
  have h42 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,33),(3,36),(2,35)] 1 477876885428904521582 0x19e7dfbf65b7e5ef6e0 = true := by decide +kernel
  have h43 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,33),(3,36),(2,35)] 477876885428904521582 := Cheap.CC.cast (Cheap.CC.of h42) (by decide)
  have h44 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,33),(3,36),(2,35)] 477876885428904521582 0 71 0x1001bffefffe580000000114f13001dffafffe5c0000000114f23311115000f6bdef7a5ee000000111f111001ff7cfffe1ff000000114f1001fffcfffe5fffc0000114f000c018010040080180020013fe7f8fe1ff3fe000100000000200000400000030f3000000000100000008003000040881000204400802001bbf77ee65dfbbf770130f20000408811000004008020003bf77eee59fbbf77e100000000000020000800030f2200000280500001000804200007d7fafe5f6bfd7fa120f2420000000014008050020020000005febe57fa7f5fe120f13300000008110000040080200000017eee5dfb9f77e120f100000000000100002000200000000ffe4ffff8ffe124f11110000000007e4fffd9f7e114f10000000000e5ffffbfee114f = true := by decide +kernel
  have h45 : Free.Cover 36 ([(23,33),(3,36),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h44)) h43
  have h46 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,36),(2,35)]) (mask := 0) (j := 33) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h45
  have h47 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 34 37 0x1003fefdfffe3fe000000114f221433003bff5f7fe3effd7000114f20000010020000080100020037feffdbe3ff7fef80120f40000110220000881102230001eefddfa3d77eefdc120f2000001042080108210402000000fbdf63ef5defbc120f20000000020000080100020000003fdfe3ff7beffc120f10000001fffe3fffd7ffe114f100000001ffe3ffff5ffe114f1000000003fe3ffff7bfe114f111000000000fe3efff7cfe114f111000000000043fffb7ff6114f003fefff7be3dfd9daf6011f = true := by decide +kernel
  have h48 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,37),(3,36),(2,35)] 1 2351940618898256689020 0x7f7fbb9bc5c2f7f77c0 = true := by decide +kernel
  have h49 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,37),(3,36),(2,35)] 2351940618898256689020 := Cheap.CC.cast (Cheap.CC.of h48) (by decide)
  have h50 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,37),(3,36),(2,35)] 2351940618898256689020 0 63 0x3004008000000040000002003ff7beffc7fbf80000120f2221111143344007be67b7cc7ef998000114f0040180300400c0180002003fe7fcbf87f3fe7800120f004008010000040080002003ff7fedfc7fbff7c00120f1004008000000040080002003ff7fefbc7fbff7f80120f3000008010000040080002001ff7feffc5fbff7fec120f420000080000000400800020001f7feffc7dbff7fec120f441200000a0000000400a00420000f5febfc7eaff5fe8120f2000008010000040080002000077feffc7f3ff7fec120f3322000037feffc7fbff7fec110f442220000080110420c40880020000077cef85f2be77cc120f10000007fffc7fff3fffc114f12000000000080040280402000000007f47ebfd77ac120f1110000000007c7f7fbfe7c114f = true := by decide +kernel
  have h51 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,37),(3,36),(2,35)] 2351940618898256689020 63 71 0x111007d7effbfc7f0000000114f = true := by decide +kernel
  have h52 : Free.Cover 36 ([(23,37),(3,36),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h50)).app ((Cheap.HC.of h51))) h49
  have h53 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,36),(2,35)]) (mask := 0) (j := 37) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h52
  have h54 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,38),(3,36),(2,35)] 1 2183486658884614582264 0x765df6eba5bdf96ff80 = true := by decide +kernel
  have h55 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,38),(3,36),(2,35)] 2183486658884614582264 := Cheap.CC.cast (Cheap.CC.of h54) (by decide)
  have h56 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,38),(3,36),(2,35)] 2183486658884614582264 0 71 0x10077fdffffa700000000114f11000030000080000000003007ecff9ff27e0000000120f1007f7dffffa7f0000000114f1007fddffffa7fc000000114f007ffdffffa7ffc00000114f00200a040100802800002005ff5f3fea77fd70000124f000010020000080100002007feffcffa7f7fee000120f2443007feffdefa7f7fefe00110f000210400800082104002007defbdf3a6f7defb80100000002000100000000030f5000090120200480101202001f6fedfda5b7f6fed8120f34220000000220040880002020003eefddfa3b77eefd8120f4200001020040088110200200000fddfba775eefdd8120f31320000003dffa7f7faffd8110f10000000200004000080020000001dffa7bff5f7f8124f100000007ffa7fff77ff8114f11100000000ffa7dff7ebf8114f = true := by decide +kernel
  have h57 : Free.Cover 36 ([(23,38),(3,36),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h56)) h55
  have h58 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,36),(2,35)]) (mask := 0) (j := 38) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h57
  have h59 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,36),(2,35)] 1 2324284510160899989488 0x7dffed5f677b3edff00 = true := by decide +kernel
  have h60 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,36),(2,35)] 2324284510160899989488 := Cheap.CC.cast (Cheap.CC.of h59) (by decide)
  have h61 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,36),(2,35)] 2324284510160899989488 0 71 0x111007cfbffdf67c0000000114f1003ffbe7ff64ffee0000100400408000100100000024f2000020440801102200002007ddfb9f766efddc000120f43000020440001002000002007ddfbb7766efddf000100020000080000000000030f2444007fdffbdf67effdfc00110f320001202404000010024020006dfdbfb676fedfdb0120f3000000000000100000103000008050020000280402000017faff47ebfd7fa0130f2000000440801102200402000007bbf766ef5dfbb0120f30000008410020002084020000037bef65efbdf7b0120f1110000000ffe67ffcefff0114f45111111100000001fc25ff879ff0114f = true := by decide +kernel
  have h62 : Free.Cover 36 ([(23,39),(3,36),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h61)) h60
  have h63 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,36),(2,35)]) (mask := 0) (j := 39) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h62
  have h64 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 40 41 0x222214001002080000200400002006fbde7bee7defa0000120f44002044080000020040003005fbbf77ee7ddfbb000120f2000240480800202404802007dbfb7f4e6dfdbfb40120f333000000081002204408802007bbf77ee65dfbbf760120f20000400800002004000030003bff7fee79ffbff60120f21100000003fee7ffdebfe0114f10000000006e7ffdfff60114f007befcf7c67b7ffbf60011f = true := by decide +kernel
  have h65 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 41 42 0x230000a0040080500000002007f5eebfd67afe00000120f34007fefbffde7ffb80000114f2234005f7beb7de7bdf78000100000400800040080000020f2334007f7fefbde7bff7f800110f4000400801000400809002007b7f6fece5bfb7f6c0100008010000200000000030f00008050080140280500300007faff5e6afd7fac0120f40000001000204400810020000006efdc7bbf77ec0120f511114400000007bde77bde7780111f000000000080500a01402000000007d67aff5f680120f0077febbbce7eff777c0011f = true := by decide +kernel
  have h66 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 42 43 0x222223334007eff5ffbe77fe00000110f254000300600001802000002007cff9fb3e67fcff800120f3000100280100a01402002007ebfd7eae75febfc00120f24000300600001802006002007cff9ff2e67fcff980120f5000101a0100680d01a0020000fe5fcbe15f2fe580120f55000000dffbe7ffe7ff80213f0000000080210842108030000000f7bc6f7bcef00121f00277d5faae7dfeeff80011f = true := by decide +kernel
  have h67 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 43 44 0x33005dffbff7e400000000110f22000200400001000000002007ddfbff7e6fc000000120f233007fbefff7e7fee00000114f2224000200400001000004002007dffbff3e6ffdffb00120f4000200400001000004002007dffbff5e6ffdffb00120f4000200400001000004002003dffbff7e2ffdffb00120f0000042080002200c80030003fbdf77e79dff3700220f00000420800002004800300003bdf77e7f9ffb700220f000004108000020040003000003ef77e7fd7fbf00220f0000001fb7e7fefddf00300000000400001002000220f0000000000010020000020000000037e6ffdffb00120f0000000017e7feffdd00300000000000001002000220f005b8eb5f1e3bb7df900011f = true := by decide +kernel
  have h68 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 44 45 0x22333006bff7fefe400000000110f223233007bdf7bef65efb00000100000004008010000000020f23000002000002004028002000bfd7fafe4febfd600100040000400001000000030f200000480800202404800300000b7f6fe5fcbfb600120f20000001fafe7fefdde00300000000400001002000220f00000003afe7feff9e00300000000400001002000220f000000000002004000002000000006fe5ffbff600120f000ff57befe67ef9b600011f = true := by decide +kernel
  have h69 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 45 46 0x23140018020000040080000020067f8ff9fe3fe000000120f2340009002004048080000020076fededbe37f6fe000120f3334000800600c0480b0040020004fe9fd3e27f4fe800120f3000000010024040090002000006fedfc3fb7f6c00120f0000006b5ac6b5a5680030000001485214a529400221f0000000000040080100020000000fdfe3ff7eec00120f00000000000400801000200000003dfe3ff7fac00120f000000000004008010002000000005fe3ff7fe400120f007bfbdedfe6ff76b400011f = true := by decide +kernel
  have h70 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 46 47 0x2333006ff5ffbfe7fe000000110f2334006ffdfbbfe7feff8000110f3344006ffdffbfa7feffd800110f54001042000100210400002000fbdf7bee5defbd800120f0000020000000100200020001fdffbfe7deffd800120f000000000000010020002000000ffbfe7feefd800120f000000000000020040003000000003fe7fdffb000220f007f777bbfa5dfeff000011f = true := by decide +kernel
  have h71 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 47 48 0x33004ffbff7fe600000000110f005efbff7fe7e0000000100200400000000000000020f222333000020040080100000002005fdafb7f67ede00000120f33334544005f7be77de7bdf70000110f334005ffbfb7fe7fdff8000110f33554004008010020000080002001ff3fc7fc7f9ff0000120f333545004000010020040000002001ff3fe77c7f9ff3000120f2000042084100010420002000fb9f73ee3dcfb9000100300400000022000000030f3440000200400801002000020001dbfb7f67cdfdb000120f3400001bff7fe7fdffb000110f000000000000020040003000001ff7fe7fddfb000220f3006ecaf177e3ddd7f000011f = true := by decide +kernel
  have h72 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 48 50 0x10000300000c0180000002007f8ff9ff27e0000000120f334007fedfdffa7f7c00000110f24000010000040080000002007feffddfa7f7fec000120f20000100000400800000020003effdffa7b7fec000120f00001000004008010000200002ffdffa7f3fec000120f000005008000020040003000002fd7fe7fd7f8000220f0000007dbfe7fef7c000300000000400001000000120f0000000080000203400030000003d7fe7fdf88000220f000000008000020040003000000057fe7fdff0000220f007fbdbddfe7bb734000011f222223350000080200600c0080002003fe7fcef87f3fe6000120f004008000020040080002003ff7feff47fbff6000120f30000080801202404800020003b7f6fec79bfb6000120f000008000020000080002000037feffc7fbff6000120f3000001febfe7fedfc000300000000400001002000220f30000000000200400800020000003effc7fbfb6000120f3001ddefeef67bb8ba000011f = true := by decide +kernel
  have h73 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 50 51 0x22223000000000080100200002007fdff9ff67effd8000120f000020000080100200002007fdffbff27effd8000120f3000020801082104200002007bdf7bef45efbd8000120f400006008018010060000200039ff3fe678ff98000120f0000200000800002000020000dffbff67effd8000120f34000004108000000000003000003eb7fe7fd7f8000220f000000000080100200002000000fbff67efed8000120f00755ff9ff87ae6f8000011f = true := by decide +kernel
  have h74 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,36),(2,35)] 1 95835785981394944 0x1547a23bc3100000 = true := by decide +kernel
  have h75 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,36),(2,35)] 95835785981394944 := Cheap.CC.cast (Cheap.CC.of h74) (by decide)
  have h76 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,36),(2,35)] 95835785981394944 0 70 0x22222000240400901200000002007cbfb7f6e6c0000000120f2222224000240400901000000002007dbdb7f6e6dfc00000120f33114003bff777fe6eff00000114f000040000100200400002007fbfd7fee7dff80000120f000040000100200400002007fbff5fee7dffb0000120f000040000100200400002007fbff6fee7dffb0000120f3345000040000100000400002005fbbf77ee7ddfb0000120f000002000100008000002006c08360003020d000010013f5c1fae4fd720000033f344007bbf77eee5dfbb0000100040080100200400000020f30000c0100200600c00002007f3fe7fc679ff30000120f14004c000180013000000020033fdf67fa6cff70000124f4000040000100000400002003fbff7fee3dffb0000120f40000400001000004000020003bff7fee79ffb0000120f3000008108002080000003000013e77fe5f5ff0000220f3000005f7bfe7fe7f0000300000200400001000000220f000000400901202400002000003b7f6e6df9b0000120f3000000008000020000003000000377fe7fdfb0000220f000000008000020000003000000177fe7fdfd0000220f = true := by decide +kernel
  have h77 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,36),(2,35)] 95835785981394944 70 71 0x33003fbff7fee000000000110f = true := by decide +kernel
  have h78 : Free.Cover 36 ([(23,51),(3,36),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h76)).app ((Cheap.HC.of h77))) h75
  have h79 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,36),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h78
  have h80 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 52 53 0x22333330079f7efdfa740000000112f34000000000200400000002007f7faffde7bff00000120f4000080000200400000002007f7feefde7bff60000120f3115007bffef7f65effe0000114f000080000200400800002003f7feffde3bff60000120f5000080080300200c0000200033fe7fce79ff20000120f000008010220400800003000037eefdc7bbf60000120f3000000000200400800002000001effde7bfd60000120f0055ffaeff63bb9e0000011f = true := by decide +kernel
  have h81 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 53 54 0x2333007affdffbe700000000110f21007ffedfffe3ffe00000114f1007fff5fffe3fff00000114f1007fff9ffee3fffc0000100000040000000000000024f0001080104200410000020006f7defbc77bec0000120f00007ddfbfe7f6fc0000300000200400001000000220f000005dfbfe7fe7c0000300000200400001000000220f000000000400801000002000003dffbe77fac0000120f3003afe5ffee777340000011f = true := by decide +kernel
  have h82 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 54 55 0x1312130055fbbf77e600000000110f220075febdd7e2ff5800001000a0100280500a00000020f3007dffbfb7e6ffd80000100000000080100200000020f000100008020401000002007edfbf6dc7b7e80000100002000100008000000033f007fffbfffa7fff80000114f3424007dffbff7c6ffd80000110f0000ef3bdee7ade80000300001084210042100000221f140000003fbfe7fef00000310f0076bfbdbd87eff00000011f = true := by decide +kernel
  have h83 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 55 57 0x22215002f16d78963c5a0000010050e82874043a000000023f20057fefff5e7bfe00000011f223134007bfe7fefe5ffa00000110f300040100300600c0000020073fe7dcfe1ff300000120f2312007dff7fbf67f7f00000114f0004000010020040000020003ff7fefe57fb00000120f40000400811020040000020003bf77eee59fb00000120f20067fe7dfb671ff00000011f = true := by decide +kernel
  have h84 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 57 58 0x20008401084210000000030076bdef7bc6e0000000121f24006bfd7f2fe5fe800000100140080500201000000020f34006ffdffbfe7fec00000010f2000200400001000000001007dfdbff7e6ffc00000020f312005ffdfbffa77fc00000114f1000ffdffffa6ffc00000114f0002004048010100000020005fdbfb7e67ec00000120f0000000040000100000020000fdffbfe7eec00000120f00001dffbfe7fcc00000300000000400001000000220f003ebdff27a66dc00000011f = true := by decide +kernel
  have h85 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 58 59 0x23311334006f7bdef7a5e0000000111f1007fbbffff67f8000000114f111007fe9ffff27fe000000114f1007ffbbfff67ff800000114f0000404000201000000020008000400020000000010077bbbbdfc5ef800000033f1000ffbffff66ff800000114f150003fbff7fe7bd800000110f0000081080020a00000030000f3ef7fe5e5800000220f00772bbfdfe6af800000011f = true := by decide +kernel
  have h86 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 59 60 0x21007fd7fffee7fc000000114f1007ff5fffee7ff000000114f1007ff7bffee7ff000000114f000020000080100000001007fd7fbff67ef000000020f3140000a2801140280000001007d557eaea757000000023f007ff7dffce3ff000000100000020010400000000024f12007ff7fffae7fd000000113f1001ff7fffee5ff000000114f000075ffbfe7f6000000300000200400001000000220f1000000210020800000002000037defbc77b000000120f000000010020040000002000007feffc7fa000000120f003fd5bbbce5f2000000011f = true := by decide +kernel
  have h87 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 60 62 0x1007fdefffbe7fc000000114f2000006000300000000002003fd9dffce7fc000000023f31000704c28261c000000010058db2c7d863c000000023f150048186404220400000010037c79be3c5f0000000023f00005dffbfe7f4000000300000200400000000000220f00000044088110000000200001fbbf766e8000000120f007fdedef7e7f0000000011f22007fefffb7e7fa000000100000000080004000000023f0008010000040000000010077eeffdfe3fe000000020f007fefffe7e7fa000000100000000080004000000023f15007feffff5e7fa000000113f200000400800000000000300000bff7fe7fc000000220f0077efff0de3fc000000011f = true := by decide +kernel
  have h88 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 62 63 0x2111007d9ffff3e7c0000000114f1007f3ffff7e7f0000000114f007fbeffdfe7e8000000100000000200010000000023f2007fbfff9fe7e8000000100000000200010000000023f40000200c018020000000200039ff3fe6788000000120f0000000801000000000020001bff7fee7d8000000120f005d3efdbfe798000000011f = true := by decide +kernel
  have h89 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 63 64 0x21005f7fffefe400000000114f100777fffefe700000000114f1007e7fffefe7e0000000114f1111004000080001000000002003e5f77cfe6f0000000124f2111400040000900010000000300200424008480000000200516bda2f6340000000134f14007f7bffbfe7d0000000113f214000000c000600000000020074171a0b8500000000100096804f40270000000033f1100180008000600000000200676ff3f7e1f0000000023f11002400100001000000002005b7dedfee6f0000000023f007f7ffebfe7d0000000100000000400020000000023f11000300410020c00000001007c7dbe7ec730000000023f000100200000800000001007e7fdffbe770000000020f1007f7fffeee7f0000000114f1007f7fffef67f0000000114f004100883001000000003003e7f77cfc6f0000000124f000000300600c0000000200007fcff9e720000000120f00164bd87a47e0000000011f = true := by decide +kernel
  have h90 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 64 66 0x11500500c6806a4000000001002cf297794380000000023f2002c075603a30000000010011f889fc44c0000000023f20008040402020000000010055fbebfde5c0000000023f1007dffffb7e7c0000000114f2007dfecff767c0000000011f1003effffdfe000000000114f1007e7fffdfe7e0000000114f111007e5fffcfe7e0000000114f007efdff7fe7a0000000100000000800040000000023f0028bc445e22200000001005643aba1c5c0000000023f2000004000200000000002002628d214618000000010058d32ce98660000000033f007cffff97e7e0000000100020000600000000000024f1007effffdfa7e0000000114f110006ffdffbe760000000110f003e5de6f7a760000000011f = true := by decide +kernel
  have h91 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 66 67 0x111007bf3ff7f6780000000114f211007bffbf7ee780000000114f1007bffff7f6780000000114f1007bffff7fa780000000114f1003bffff7fe380000000114f11001bffef7fe580000000114f007bf7dffe2180000000011f = true := by decide +kernel
  have h92 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,36),(2,35)] 0 0 63 0x110077dffeffe700000000011f11120077fbffdfe600000000011f11111220075ffefff6700000000011f32111120036fdb7eda700000000011f1111111211120057faffd7e600000000011f131110067ff3ff9e700000000011f20057fffffee700000000015f1130006003001000000000030071fbcfde6600000000021f113001528e947020000000020062c71638a100000000021f3100777ffbffc700000000011f110037efff7fe300000000011f00008c046021000000002001773fb9fc400000000021f31000113c89e440000000020006e83741a200000000021f = true := by decide +kernel
  have h93 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,36),(2,35)] 0 63 71 0x1311100377dfbefc000000000011f00461b30d9840000000020011e4cf266000000000021f110067ff7ffbe600000000011f1113007113c89e440000000020002ac1560a300000000021f130075ffefff6700000000011f0002005802c00000000020074ffa7fd2700000000021f41100753be9df460000000020002040600a100000000121f = true := by decide +kernel
  have h94 : Free.Cover 36 ([(23,67),(3,36),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h92)).app ((Cheap.HC.of h93))) (Cheap.CC.zero (N := 36) (st := [(23,67),(3,36),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h95 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,36),(2,35)]) (mask := 0) (j := 67) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h94
  have h96 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 68 70 0x111000ffff3ffe400000000114f0053206990a4000000001000cde966f4000000000023f005312690924000000001000ced9676c000000000023f2004ffeff77e400000000011f1110063fffcffe600000000114f1006efffdffe600000000114f1006f7ffdffe600000000114f1006ff7fdffe600000000114f000402020140000000002006bfd7dfea600000000023f110041e080f040000000001002e0f5f07a600000000023f21000ffffdffe400000000114f006a775ffbe400000000011f = true := by decide +kernel
  have h97 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,36),(2,35)] 0 70 71 0x3fb7f7f7e000000000100004008080000000000024f11000001000180000000001003fbcffde6000000000023f1003fff77ffe000000000114f110037fff6ffe000000000114f21003ffff7ff6000000000114f003ff577ef6000000000011f = true := by decide +kernel
  have h98 : Free.Cover 36 ([(3,36),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app ((h5).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app ((h24).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app ((h36).app (((Cheap.HC.of h37)).app (((Cheap.HC.of h38)).app (((Cheap.HC.of h39)).app (((Cheap.HC.of h40)).app (((Cheap.HC.of h41)).app ((h46).app (((Cheap.HC.of h47)).app ((h53).app ((h58).app ((h63).app (((Cheap.HC.of h64)).app (((Cheap.HC.of h65)).app (((Cheap.HC.of h66)).app (((Cheap.HC.of h67)).app (((Cheap.HC.of h68)).app (((Cheap.HC.of h69)).app (((Cheap.HC.of h70)).app (((Cheap.HC.of h71)).app (((Cheap.HC.of h72)).app (((Cheap.HC.of h73)).app ((h79).app (((Cheap.HC.of h80)).app (((Cheap.HC.of h81)).app (((Cheap.HC.of h82)).app (((Cheap.HC.of h83)).app (((Cheap.HC.of h84)).app (((Cheap.HC.of h85)).app (((Cheap.HC.of h86)).app (((Cheap.HC.of h87)).app (((Cheap.HC.of h88)).app (((Cheap.HC.of h89)).app (((Cheap.HC.of h90)).app (((Cheap.HC.of h91)).app ((h95).app (((Cheap.HC.of h96)).app ((Cheap.HC.of h97))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,36),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h98
  exact h98

theorem seed36 : checkOwnerSeed 36 36 = true :=
  Free.cover_seed r36 (by decide) top36

set_option maxHeartbeats 0 in
abbrev top37 : Free.Cover 36 (Cert.seedSt 36 37) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 0 3 0x1000000000016ffdffff8114f000000000007dfddfff8100000000001000220000024f2000000000017ff1fffe8100000000000000a00010024f211000000000005d806ac00100000000000227f113f8023f000000000016cfbf3ff8011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,37),(2,35)] 0 0 31 0x1113111133000000000055b7edbf64011f2000000000057fbffdff4011f1122000000000047ff7ffbf4011f2000000000057ffbffdf4011f1114000000000057bff7fef4010f220000000000577ffbffd4011f1122000000000057efff7ff0011f1121000000000017fdffeff4011f11111000000000057f2ff97f4011f231111111330000000000433f59fac4011f121000000000053ffdffef4011f3111112000000000055e7ef3f70011f31000000000056fff7ffb4011f11000000000001e44f225020000000000561ab0d584021f141000000000057faff7fe4010f3121000000000000400200103000000000017adfd6fe0021f = true := by decide +kernel
  have h3 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,37),(2,35)] 0 31 71 0x2108421002000000000015ef7bdef0022f11113000000000053fedff6f4011f1133000000000055feeff774011f11123000000000056eff77fb0011f000000000001000c006020000000000567ff3ff94021f = true := by decide +kernel
  have h4 : Free.Cover 36 ([(23,3),(3,37),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h2)).app ((Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (st := [(23,3),(3,37),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h5 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,37),(2,35)]) (mask := 0) (j := 3) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h4
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 4 6 0x2000000000014a11a708c10000000001c31ee58f50023f000000000000cc04660810000000001d733eb99d4023f0000000000d7fed7ffd8100000000010001200004024f21110000000001d7f6fffe5c114f0000000001d73fe3ff5c011f11000000000014259a32cc10000000000c31a658d20023f10000000000d7fb7fffec114f140000000000040200010010000000000d3fdedfee4023f1110000000000d7fb7fff2c114f1000000000000004000082000000000017ff3fffe0124f0000000000d7bbfdffa8011f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 6 8 0x111000000000557fbbfff70114f10000000007977bffef78100000000000080001000024f110000000007d5fbfeff7c114f2000000000014000e000410000000007c3fbf1fd78023f0000000005d7fcffff7c100000000020001000000023f0000000005d7feefff7c100000000020001000000023f110000000005d7fefdff7c113f10000000000d7fbffff6c114f000000000715f9edff6c011f1000000000357fdffffb0114f211000000000356fdefffbc114f20000000003d7f9feff3c100000000000006000080024f10000000003d7fdffff3c114f10000000001d7fdffff9c114f000000000356fff6ff1c011f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 8 10 0x10000000017d7effffd00114f000000000010100200003000000001ec7effdfde0124f1000000001f97effffdf8114f210000000017d6fbfffdfc113f0000000017d7f9fffdfc100000000080004000000023f000000000f5569aead3c1000000001082961150c0024f410000000013d67fc7f9fc100000000040180100400020f0000000017d7fbfbfdfc100000000080004000000023f000000001084210840103000000000f53def73dec121f000000001696fdb37dfc011f11000000000fd3f7fbfefc114f1000000000fd777fffefc114f200000000019250cd28641000000000e458f32c698023f000000000bd7edfffefc100000000040002000000023f000000000bd7fddffefc100000000040002000000023f000000000bd7fdfefefc100000000040002000000023f11000000000fd7f7fedefc114f11000000000fd7f7fef6fc114f111000000000057f7effeec114f1000000000017f7fffef8114f000000000fd34fded6e8011f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 10 11 0x840890003000000002fd77bf76a00220f531111000000001485294a5280300000000085294a52940221f110000000008012100202030000000037565effcbd0124f4111111110000000021c0043c00843000000000e0699c1d338224f1000000003fd79ffffbfc114f1000000003fd7d7fffbfc114f13000000002500108009401000000001ad7ed6ff2b4023f000000001ec3935d727810000000021146c228984024f000000000e46071703981000000003191f8c8f864023f000000002fd7f7effbfc100000000100008000000023f000000000200400001001000000003dd7bff7fafc020f000000002fc7f7f2fbf81000000001010080c0004023f51112000000001110622208443000000002a479d4db3a8124f1111110000000007d3d3ff7a7c114f22000000002d47b546bb70011f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 11 12 0x2004000002000000006fd5ffbff600120f1000000007ed7bffff7e0114f000000000010400200002000000007f47bffdf7f0124f21000000005fd6effff7fc113f000000004000000020041000000003fd7feffd7f8020f22000000000400020001002000000000a00051002881000000007197f8cff464033f51000000005fd7efeff7fc113f51120000000077d7beff77dc114f111000000007fd7afffb5fc114f3333110000000001c77bdef7bc111f000000006e56fecf37bc011f = true := by decide +kernel
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 12 13 0x2014028040002000000005fc3fd7fa000120f00000000000480008000300000000f7d37fff6f00124f111100000000ef977dffefb8114f100000000ffc77fffeffc114f100000000ffd57fffeffc114f200000000bfd7dfffeffc113f000000008401084200843000000007bd6e7bdef78121f5100000000000080004000200000000040000000100100000000bbd75dffaefc033f100000000ffd77ffdeffc114f2000000007785cdfdefec011f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 13 14 0x410021040000200000001aed7defbde00120f100000000000400008000200000001ff52ffff5ff0124f100000001ffd2ffffdffc114f100000001ffd67fffdffc114f00000001000000008010100000000ffd7fbff5fec020f000000014145a022d050100000000be925f5d0fac023f000000017fd7bfbfdffc100000000800040000000023f100000001ffd6fffddffc114f100000001ffd6fffedffc114f1000000003fd6ffffdbfc114f2200000001ef537b3cdb9c011f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 14 15 0x3bfd7feff9800300000000000001002000220f00000002108421080200300000001eb53def7bd80121f100000003fdd5ffffbfc0114f2100000003ffd1ffffbffc114f00000000e59252cd39641000000031a458d328698023f200000000b58658d32d681000000034a51a52c9294023f00000003ffd5ffefbffc100000000000200000000024f5113000000006fd5fdffb7bc114f00000003b8d3d5efb7fc011f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 15 16 0x100000007f7d7ffef7f00213f00000004210042100400200000003dad7bdef7b80121f200000003ded7adef7bdc100000004210042100420021f00000002004000010020100000005ff97f7fe7fdc020f00000005ffd6ffbf7ffc100000002000100000000023f100000007ffd3fff77ffc114f100000007ffd3fffe7ffc114f1100000001ffd3fffb5ffc114f200000007f1d7e7b65ff8011f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 16 17 0xbbfd7fefe8000300000000400001000000220f0000000f9fd7fefedc00300000000400001002000220f0000000202404808000020000000ded97b7f6fe00120f0000000ffbc3fffc7f80300000000001400028000224f25231113300000007bdc37bdef7bc111f110000000fddd5dbbabf74100000000220004440088024f0000000bdf95ebdef7ec100000004204210200810023f00000008421084200840300000007bdc77bcef7bc121f11300000001fed7ffdedff8114f000000007fd7fffef7fc114f20000000bcbd3dbeed7f4011f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 17 18 0x50000000fffd7ffec0000213f20000001084010840108030000000f7b56f7bdef70121f10000001fffc3fffdfffc114f00000017ffd37ffdfffc100000008000400000000023f220000000002000100008030000000100008000400010000001e7dd73efd9f7c033f511112000000037b81bd90dee81000000188414420c2104023f4420000000000801400804030000001aff57ebf57fac120f100000001ffc7fffddffc114f33000000000357effdffbc110f333000000000057effdffac110f33000000000017effdffb8110f0000000ff7533fb5dfa8011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 18 19 0x50000000fffd7fff80000113f0000003cffd7fbfb4000200000001000004008000120f10000003eefc3ebfb7a00200000001000414008400120f0000002108421080210020000001ef595ef7bdec0121f0000003fff57fffbfff0114f0000003fffd3fffbfffc114f0000002dfd953fb3b7f4100000012024240484808024f50000002fffd7fbfbfffc113f0000003fffd7ffdbfffc114f220000001ded537bdbfbdc011f = true := by decide +kernel
  have h18 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,37),(2,35)] 1 2559966806573056 0x91846b82480000 = true := by decide +kernel
  have h19 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,37),(2,35)] 2559966806573056 := Cheap.CC.cast (Cheap.CC.of h18) (by decide)
  have h20 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,37),(2,35)] 2559966806573056 0 39 0x441113300000020000400008000200000056ff82dff75bfc124f5111000000004c100982013030000003903062060e40c10000004630c0c61118c0034f4430000006ffdd7bff7fefc010f0000006fedd5bbb7f6fc100000010120240400900020f45511115222200000005ce82e54173a010000003a005500268014023f0000002000100000000420000005fffc7fef7fff8123f10000007fff97ff77fffc114f200000018030060040100200000067fcd79fb3fe7c120f44411113330000003def53dee7bdec111f10000001fff97fff5fffc114f10000000fff97fff6fffc114f2100000001ff97fff7dffc114f2222220000000000d79ff3fe3c100000000030060040180020f3000000000197fff7ffdc114f222 = true := by decide +kernel
  have h21 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,37),(2,35)] 2559966806573056 39 71 0x30000000100000400000030000005effd7fbf40000220f30000001022044080000020000006bddd3bf778000120f0000007dbfd7fef7c000300000000400001000000220f0000007f3fd7fef7d000300000000400001002000220f0000001002004000000020000006fbdd7bff7f800120f30000004100008000800030000003edfd77bf76c00200000000000004000000030f0000004210842100420020000003deb53def7bd80121f0000004210842100420030000003ded53def7bdc0121f10000007ffe97fff7ffe0114f110000000220004400088020000007ddf17bbe7f770124f = true := by decide +kernel
  have h22 : Free.Cover 36 ([(23,19),(3,37),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h20)).app ((Cheap.HC.of h21))) h19
  have h23 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,37),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h22
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 20 21 0x440000007effd7fbe00000210f2000000ff9fd7feefdc00300000000400001002000220f000000280500a00402002000000d7ead75febfc00120f1000000ffff53ffeffffc114f4243000000dffbd57feffdfc110f43000000010800040042002000000bef7d77befbdf4123f43000000200200c00803002000000cff9d73fa7fcfc120f45000000200200c000030020000004ff9d73fe7fcfc120f2220000007f8fd17fa7dd7c011f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 21 23 0x8210420800000020000027def95f7a00000120f1000000011140040000003000003deae97fbbc0000220f320000008410820002084020000037bef556fbdf7bc120f0000008010020000080020000037fefd5fbbff7fc120f13000000fffdd7ffaffff4114f4330000001fefd5ffbdf7fc110f233000000001dd7ffbffdf4114f2000002deffd77badddec011f3000000410000840890003000001be7fd77bd76000220f2000000020841080104002000001bde796f7defa00120f000000400801000004002000001bff3d6ffdffb80120f13000001fffed3ffdffff8114f000000408811020044082000001bf77c6f9dfbbf4120f000000400801000004002000001bff7d6fedffbfc120f33300000007f7d6ffdf7bfc110f222000000ff6bd3fadf7ed8011f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 23 24 0x2000005ff3fd7fe7fd000300000200400001002000220f530000008000100002000020000077ffb87ff7dffe8124f4443000006ffdfc3ff7feffc110f4433000006ffdfd3fd7feffc110f4445000000000004801012003000002dfdbd37f2fedfc120f4330000007fdfd3ff77effc110f222000007fd7f87fd36f3fc011f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 24 25 0x9ffbfd7fe800000300000200400000000000220f300000dfbbfd7feff8000300000200400000000000220f2300000210420040002004200000defbdd3bef7def8120f443300000dffbfd5feffdff8110f400000defbdd6bef7def8100000210020040082104020f443300000dffbfd7beffdff8110f200000300600400802004200000cff9fd3ee7fcff8120f433000001ffbfd7fedfdff8110f0000001042004000210420000006fbdd7bef7def8120f22200000b7bffd0aed6f77c011f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 25 26 0x10000040000003000017feffd7f9000000220f300000400801000000000200001bbf7fc7fdf80000120f000008010000040000003000017f6ffd7f9ff0000220f00000408811020044000200001bf76ec7ddfbbe00120f24000013fe7f87f9ff3fe010000040100100400c018020f400000400001000004008200001bff7fc77dffbff4120f544000000000011002044082000003bf77c6fd9fbbf4120f222000016b7ef977dbdefdc011f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 26 27 0x2000009010000000000003000034eeffd7fbfe0000220f3000008410801002080003000037bed7d6fbdf7800120f43000008100200400801003000037eefcd7bbf77ee0120f22533000000200400801002002000037defbc77bef7dec120f433000008012004008080003000016fedfd3f97f6fec120f43330000000002004000010020000006efdd7bbf77eec120f22200003fefde47f9f7df3c011f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 27 28 0x2f7bded7b0000000300001084210040000000221f00001002004000000000200006f7dff97f7f00000120f100000c011140040000003000073deae97f3fc0000220f00001002004000000000200006fedff97f7fe0000120f00001000004000010000200006ffdff97f7fec000120f500001102200400811000200006efd9f93f77ee800120f300001042084100210000200006fbdd796f7def800120f00007dffbbd7f6ffdf80300000200400001002000120f00001002004000010000200006ffdfd97f7feffc0120f451300000080401000020100300003f7fb6c7f6fdfec0124f00006ffdff96f7feffdc100001002004000010020020f4433300006ffdff97d7feffdc110f4333000003fdff97f7beffdc110f22333300000001ff97f7febfdc110f2313000000000097f7feffcc110f00003f4d98d6d7b9bfac011f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 28 29 0x208410820000000030000cf7bef55ee000000120f0000200400800000000020000dfbbff57eff80000120f0000200404808010000020000dfdbfb576fec0000120f0000200400800002000020000dfebff57effc0000120f0000600c018020060000200009ff3ee57cff9fe00120f243330000a010028040000040200005febfd53aff5febc120f00002004008000020040200005ffbff57e7fdffbc120f3300000014028040020040200001febfd57adf5febc120f2430000000bff57effcffbc100000000000000020040020f220000ef8fedd3e5de7ff8011f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 29 30 0x84100008400000030001f5beffd75bc00000220f0001084210840100000020000f6bdef53dee00000121f20000080100008408000030001f7beffd75bf00000220f0000400801000004000020001bff7eed7dffbfe00120f30000400801000000008020001bff7fad7dffbff00120f430001fffefed7dffffbe0114f330000400801000000000020001bff7fe97dffbff78120f222220001fc3fea97dffcff70011f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 30 31 0x200008000020000080000200037feffdd7bff60000120f00008010020000080000200037fef7dd7bff7f000120f0000c0180300200c0000200033fe7ecd79ff3fe00120f400000010020000080100200037feff5d7bff7fe00120f0000a0040280000a0140200035febfd56aff5febc100000010000010000000030f4330000006ffdd7bff7fefc110f222330000000001d7bff7fedc110f2220003feef67d6bff47fc0011f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 31 32 0x500a014020040000020002fd5febd57f800000120f250001012004040090120020006fedfd3d37f6fed00120f30001002004000010000020006ffdffb977feffdf8120f22200000120240400100000200001edfdbd37d6fedfc120f4332000003dffbd77faffdfc110f223311130000000001c77bdef7bc111f21110000000000977ff7efec114f1110000000000577effefd4114f0007fdffe7977db3ff84011f = true := by decide +kernel
  have h35 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 32 33 0x111000bff77ffc680000000114f000300600c00800000002000c7f9ff3d670000000120f1000300600400800000002000cbf9ff3d678000000120f5000280400a00400000002000d7baff5d6bf800000120f000200400800002000002000dff3ff7d6ffd00000120f4000200400800000000002000dffbbf7d6ffdf8000120f3330002344688c00a0300002000dcbb95706e5dcb800100000000001010000000030f3000200400000002004002000dffbff7c6ffdffbfc120f22000200c018020040080020001ff3fe7d4bf9ff3fc120f24432000000400b0060040180200000027f4d69fd3fa7c120f33300000003f7d6ffdfbbfc110f2111110000000003d6e7ffdcbc114f11000000000016fffbdff8114f000b3b7bdfc6bef7beb8011f = true := by decide +kernel
  have h36 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 33 34 0x111000fffcfffd000000000114f111001ff6effed5ff000000114f1001ffeefffd5ffe00000114f1001fffafffd5fff80000114f2000404009010024000002001bfb7b6fc5fdbf8000120f000400801000004000002001bff7defd5ffbfc000120f43333000cc198330460000800200133e678cd19f33e000120f000480901200400008002001b7f6fed95bfb7f6f8100000000000000480100030f430000008010004048090030000076fedd5bf37f6fc120f3120000003000040000c0003000000cdffd1bfef37fc124f31111110000000006c5fbddbf78114f1110000000000d5feffbfcc114f1000000000015ffffbff8114f000ff6b9bf95ff6fff68011f = true := by decide +kernel
  have h37 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,34),(3,37),(2,35)] 1 1160879219823861290716 0x3eee6f7bd3fddbd6dc0 = true := by decide +kernel
  have h38 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,34),(3,37),(2,35)] 1160879219823861290716 := Cheap.CC.cast (Cheap.CC.of h37) (by decide)
  have h39 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,34),(3,37),(2,35)] 1160879219823861290716 0 71 0x111003effd7ffd2e0000000114f000401208000100000003003beedf7fd3ee000000124f1003ffedfffd3ffe00000114f100088110020040800000200377e6fddd3bf700000120f10008010000000080000020037feefdfd3ff7e0000120f230008030060000180200020027fcff1fd3fe7fc000120f3500088110020040881000200377eefd9d3bf77ee80120f443200001effdfd3fd7feffc110f3120000003080021000c2003000000800010000200002000001477fc0efdd1dfc134f310000001fffd3fffb7ffc114f100000001ffd3ffff5ffc114f3111000000003fd3f7ff76fc114f111000000000f53ffef7efc114f110000000001d3ffbf7fd4100000000000000000008024f = true := by decide +kernel
  have h40 : Free.Cover 36 ([(23,34),(3,37),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h39)) h38
  have h41 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,37),(2,35)]) (mask := 0) (j := 34) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h40
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 35 38 0x1003fff7fffc000000000114f111006fff5fffc200000000114f1007fbf7fffc7f8000000114f24000004008000000000002005ffbbf7fc7fdf80000120f224400004608c100210040002004fb9f53ec7dcfb8000120f223000004080100220440002005fbbf76ec7ddfbbe00120f3100000500a004000040082000002ff5fc3fd7faff4120f310000007fffc7ffedfffc114f30000001002004200410820000006f7dc7bdf7bef4120f00000000200004020080200000001dfc7fbfddf7c124f5111111000000000002000040002000000001fc4fbf99b7c124f10000000007c7fffdff7c114f1000000000007fffdfff8114f002fbfbdefc7ff67db78011f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 38 39 0x3007dfdffff97c0000000114f1007efdffff97e0000000114f1007ff9ffff97ff800000114f2223003fe7fcdf97f3fe7c00100400003000004018000020f000010020000080100002007feffdfd97f7feffc0120f2000010020000080100002000feffdff96f7feffd8120f330000108210020841080020003ef7def9577bef7d8120f0000100200000801002020000effdff97e7feffd8120f00001012020048090120300000fedfd97b5f6fed8120f420000000202004801010020000006dfd97b7f6fed8120f1111100000000fe977fd6eff8114f1000000001f97fff7fdf8114f007cfbf7dd966df7edf8011f = true := by decide +kernel
  have h44 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,37),(2,35)] 1 2024344950813987561440 0x6dbd6dff537b55dfe00 = true := by decide +kernel
  have h45 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,37),(2,35)] 2024344950813987561440 := Cheap.CC.cast (Cheap.CC.of h44) (by decide)
  have h46 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,37),(2,35)] 2024344950813987561440 0 65 0x111007ebbffdf57f8000000114f111007ff1fffe57ffc00000114f13007ffb7fff57ffe00000114f2211130008048100102012000030057eb6afd475fac0000124f1000000040000100200002007fdff9ff57effdc000120f332001000044000110200402002fddfbbf53eefddfb0120f30000200400000002004020007dffbff576ffdffb0120f00002084100201420840200001d7baf55eabdd7b0100000200400010002000030f000000040000100200402000007fbff57ef7dffb0120f5112000001ffdf57fbcfff70114f10000000400000002004020000007bff57eff5ffb0120f311100000017ff56ffeddff0114f100000001ff57ffefdff0114f1000000000057ffefffe0114f = true := by decide +kernel
  have h47 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,37),(2,35)] 2024344950813987561440 65 71 0x1006ffbffff5600000000114f111111110078f2ff5e57c0000000114f = true := by decide +kernel
  have h48 : Free.Cover 36 ([(23,39),(3,37),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h46)).app ((Cheap.HC.of h47))) h45
  have h49 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,37),(2,35)]) (mask := 0) (j := 39) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h48
  have h50 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 40 41 0x22234000240400801200400002007dbf97f6d6dfd80000120f234007fbff7fed7dffb0000110f2244007fbff7eed7dffbfe00110f3000040080000000400802003fb7f6fcd7dbfb7f40100000801000024008000030f335003fb7f6fe97dbfb7f60100400009000024040080020f33000000000000200400802000fbff7fed6dffbff60120f000008080001002020003000077f7fed6f7dfdfe0124f00000088100220440880300003f77eed5dbbbf760120f00000008000100202000300000007fed6ffdedfe0124f100000003fed7ffdfbfe0114f0069ffd7ec96f3febfe0011f = true := by decide +kernel
  have h51 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 41 42 0x2313007f5feffdd7bc000000110f22334007f7fcffdd7bff40000110f2002084008000420800002005f7bef6dc7bdf7be00100000010001000004000030f31200008400800042080100200077bef7dc73df7bec0120f33400000010000440881100200007eefddd3af77eec0120f400000090100240080900300001f6fedd5bdb7f6c0120f44000000100000440081003000003eefdd7bbb77ec0120f120000003ffdd7fefbff40113f0000000080001040020030000000f7dd7efbefdc0124f00000000001000420000200000007fdc7ffbd7fc0124f0077df9dedd76dba7fc0011f = true := by decide +kernel
  have h52 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 42 43 0x21006fdffffbd600000000114f333007ebfdffbd778000000110f223334007effdefbd77fefe000110f34007fdfffdbd7ff7ffc00114f35000400a01002805002002007aff5feb557faff580120f000180300200c0180300300007fcff9d71fe7fc80120f00000120200480901200300003edfdbd37b6fed80120f10000003002004010030020000004ff9d73fe7fc80120f00000009ca539ce6398030000000631846318c600221f004fbf7adb57dbf6ff80011f = true := by decide +kernel
  have h53 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,37),(2,35)] 1 1719162436892407727360 0x5d322be7d736dd85000 = true := by decide +kernel
  have h54 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,37),(2,35)] 1719162436892407727360 := Cheap.CC.cast (Cheap.CC.of h53) (by decide)
  have h55 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,37),(2,35)] 1719162436892407727360 0 71 0x11005fbffbf7d400000000114f22221000300600001800000002007cfb9ff3d67f800000120f54000a004020010080000020075febfd7d2ff400000120f22000200100201402800002007d7faff5d6bfd00000120f2233445007dffbfe7d6ffdffa00110f220002024040010100200020005fdbfb7d67edfdb00120f0002044080110220440020001f3be77c6b9df3b00100000801000004008000030f300001002004100210400300006fbdf796f7defb00120f00000421004210842100300000bdef795ee7bde00121f000000210042108421003000001def795ef5bde00121f0000000000000400020020000001ff7d7fbfdfd00123f00000000001001020000300000003f7c7fefdbf00124f500000001f7d7ffefdf00213f100000000f7d7feffef00114f000000000042108421003000000007795ef7bd600121f10000000000008000100020000000017d77effed00124f = true := by decide +kernel
  have h56 : Free.Cover 36 ([(23,43),(3,37),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h55)) h54
  have h57 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,37),(2,35)]) (mask := 0) (j := 43) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h56
  have h58 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 44 45 0x23311333005ef7bdef53c0000000111f233007f7effefd7fde00000114f23000400000002004008002007bff7fcfd5ffbff400120f4000420840082100208002007bdf7bef15efbdf600120f20000008000020040080020003ff7fefd5bfbff600120f0000008000020040080020000017fefd5ff9ff600120f0000007fafd7fef7de00300000000400001002000220f0000000040020140280020000003fafd5febbd600120f003efcf7cf973fd3fe00011f = true := by decide +kernel
  have h59 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 45 46 0x233007ef7ffdfd7fb000000114f222340008400801040084100020077bef75ed3df7be000120f23230008000001002084100020077bef7ced3df7bec00120f3330008002004008090100020076fedfd3d37f6fec00120f13000c0180000200c0180020073fe7fcf91ff3fe400120f20008010000000080100020007feffdfd2ff7fec00120f00000100000400801000200001effdfd3fd7fec00120f20000000000040080100030000003fdfd3ff7bec00120f005ff2bf4796fdf3fc00011f = true := by decide +kernel
  have h60 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 46 47 0x2233006ffdffbfd7fec00000110f44002ff5fe3fd7faff5000100500a01000004008000020f22001002000100210420002006fbdf7aed7defbd800120f3344006ffdffbdd7feffd800110f344000efddfbbd57eefd800100100220040080002000020f5000102200000811020002000efddfbbd67eefd800120f000000010014140080003000003febfc3ebbf7800220f2000000000000010020002000000003fd7feffd000120f007df5ff2dd4ffaff000011f = true := by decide +kernel
  have h61 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 47 48 0x30079ffff7fd7c0000000114f33000084100210400000002005f6bef7dc7bc000000120f2000104200410020040002005efbdf5bc77defb000100200000000080100000030f002004000010020040002005ffbff7bc7fdffb000120f332000204000810022040002005dfbbf7786fddfb000120f334000006004010010060002000ff9ff3fc3fcff9000120f0000040000100200400020003fbff7fc7bdffb000120f00000400001002004000200003bff7fc7f9ffb000120f00000dff3fd7feffd000300000200400000002000220f000000410000840890003000001be7fd77bd76000220f000000003fd7feffc000300000000400001002000220f007dedff5b93badfe000011f = true := by decide +kernel
  have h62 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 48 49 0x33003bf7feffd780000000110f232313000004000010000000002001fd3fe7fc7f8000000120f223440001f7feffd7dbff6000110f000000400000800080003000003beffd77bb76000200000000000004080000030f0000007ebfd7fef7c000300000000400001002000220f331300000002ffd7fbff2000210f007adf5effd7dfb4a000011f = true := by decide +kernel
  have h63 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 49 50 0x31113006fbf9dffd3b8000000114f23340077eedddf93f77c0000100080000204408000000020f3344007feffdbf97f7fec000110f32000010000140280500002007faff5de97d7fac000120f34007faff5ee97d7fac000100001008014008050000020f3004008010000040080003000010100240480900002003f67ecfd87b3f64000130f000012004040090100002000fedfdbf96f6fec000120f0000fdfdbfd7eeffc000300000200400001000000220f3000009010000000080003000034fcffd7fbff4000220f000000010000040080003000007fcffd7fb7f4000220f00000000084108210000300000001f796f7de8000120f007fbddd8fc6eb7f8000011f = true := by decide +kernel
  have h64 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 50 51 0x222223344007fdffb7f57effd8000110f54007f9ff3ee57cff98000100006008018020040000020f4006fddfbbd57eefd8000100102200408001020000020f4007fdffbfe57effd8000100002000008000020000020f3344007fdffbff47effd8000110f0000200000801002000020001dffbff57cffd8000120f3000008010000040080003000005faffd7faff0000220f3004f3dfb6cc7def78000011f = true := by decide +kernel
  have h65 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,37),(2,35)] 1 154552306391318528 0x2251480f9ac00000 = true := by decide +kernel
  have h66 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,37),(2,35)] 154552306391318528 := Cheap.CC.cast (Cheap.CC.of h65) (by decide)
  have h67 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,37),(2,35)] 154552306391318528 0 56 0x31003fff77ffd6fff00000114f334007f9fb3fe57cff80000100000004018020000000020f3344000040040080300000002007f9fe3fe57cff80000120f4000040000100200000002007fbff5fed7dffb0000120f4000040000100200000002007fbff77ed7dffb0000120f440000c0100300600000002007f3fe7bcd79ff30000120f4007fbff7ded7dffb0000100004000010020000000020f007fbff7f6d7dffb0000100004000010020040000020f000240000901202000002007dbfb7f4d6dfdb0000100000040000000040000030f440008410020042000000020077bef7ded3df7b0000120f34440008c510a31462000000200573ae75c839d730000120f31003ffff7ffc6ffff0000114f4000040000100200000002003fbff7fed3dffb0000120f3144001fbff7fed5dffb0000110f000048000000240400003000fb7f6fed6dbfb0000100000001010000000000030f3000008010000040000003000017f6ffd7f9ff0000220f000000000100200400002000003f7fed7dfbb0000120f000000010000040000003000000f6ffd7fbef0000220f33 = true := by decide +kernel
  have h68 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,37),(2,35)] 154552306391318528 56 71 0x2222223113003efbf7ff56e0000000114f222222334007fbef7fed7dfe00000110f = true := by decide +kernel
  have h69 : Free.Cover 36 ([(23,51),(3,37),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h67)).app ((Cheap.HC.of h68))) h66
  have h70 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,37),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h69
  have h71 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 52 54 0x222007effdffad77fec0000100010000040080100000020f1000500801002805000002000aff5febd47fac0000120f20001000044008110000020000fddfbbd75eec0000120f20079bfdffed6d7fc0000011f2222000280400a01402000002007d7eaff5d6bfc00000120f4000080000200400000002007f7fe7fdd7bff60000120f007f7feffcd7bff60000100008000020040080000020f000080000200400800002007f7feffd57bff60000120f3005d7ae7fe57fbfe0000011f = true := by decide +kernel
  have h72 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 54 55 0x5fffbfffd400000000114f0077ffbfffd700000000114f11001000000801000000002006dfdbfb7d6c0000000120f333007d7fbff7d6f0000000110f000220040881102000003007ddfb9f756efd80000120f314007e77bfccd7f9d80000100008800110002200000024f3000002004800012000002000dfdbfb7d6fed80000120f0002000008010020000020001ffbff7d6bfd80000120f0000fdbfbfd7eef80000300000200400001000000220f000000100a014020000020000002ff5d6bfd00000120f00557fbdfdd6aff00000011f = true := by decide +kernel
  have h73 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 55 56 0x22004210042100400000002003dcf7bded7bc000000121f321001000001002014000002006bfd6fafd5feb00000120f004008000000040000001003ff77effd7fbf00000020f000100200000801000001007eff5ffbd77fe00000020f100012800250004a000003003ed77fdac3fb500000124f30000090100000400000030001f47effd7dbf00000220f3006edf6efbd3dfb00000011f = true := by decide +kernel
  have h74 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 56 57 0x2300008010220440000000200775eefddd3bc000000120f000000000080004000002007ffeff7f57ffa00000123f007ffe7fdfc7ffe00000100000080001000000000024f10066fcdf93d37e600000100190220440481800000020f007ffefffdd7ffe00000114f40008100220400080000020037eefddf93f7600000120f0000200420841080000020003defbdf53af600000120f00000000200400800000200001effdfd3fd600000120f000000002004008000002000002ffdfd3ff200000120f005fdeff55d3bda00000011f = true := by decide +kernel
  have h75 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 57 59 0x2080008210420000002005f7bef7dc7bd800000120f2007ffbffff57ff800000114f310000010020140280000020007faff5fc2fd000000120f0000080100000400000030001f3feffd7db800000220f000079ffbfd7f6800000300000200400001000000220f4000008000000040000003000003feffd7fa800000220f007ffbefdf56d6800000011f33002ffdffbfd000000000110f33006dfdffbfd7c0000000110f234006ffdffbfd7fec00000010f52000080004000200000002000000800040000000001007f5d7faf97d7c00000033f007ffdfffd97ffc00000100000000004000000000024f2007ffdfffed7ff400000113f111003ffdf7ff92ffc00000114f0000010060040180000020007fcff9fd37e400000120f0000fdffbfd7eec00000300000000400001000000220f000005ffbfd7fe400000300000000400001000000220f003dbdffacd36f400000011f = true := by decide +kernel
  have h76 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 59 60 0x2221007df7fffed7c0000000114f11007f77ffeed7f0000000114f323111144005ef6bdef53de000000111f14007ff7dffbd7fd000000113f4003fd7f2ff57eb000000100402005008004000000020f35003ff7feffd7fb000000010f1000101000080400000002007ef6bf7f57bf000000023f32111425007b37fd9fd6cf000000013f332003ff7feefd7fb000000110f1007ff7fffe57ff000000114f3114007ef7ffde97fb000000114f11003ff7bffed3ff000000114f1001ff7fffed5ff000000114f15000040080100200000002000fb7f6fed6db000000120f000000010000040000003000077feffd7f3000000220f000005ffbfd7fe000000300000200400000000000220f002576d62f10f6000000011f = true := by decide +kernel
  have h77 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 60 62 0x21007fdbfffbd7fc000000114f007fdfdfefd7f4000000100000000100008000000023f005ad22c6916b4000000100250dd296c148000000023f3152001f57cfabc7d4000000100208810440020000000023f1007fdffff3d7fc000000114f003fdbdee7d7fc000000011f2211007befbffdd780000000114f1007f6ffffdd7f0000000114f000100000400800000001007eefdffbd77e000000020f004ac3246192b0000000100352cda9e454e000000023f007fefff77d7fa000000100000000080004000000023f007feffff3d7fa000000100000000080004000000023f007def7ef5977a000000100020081084084000000023f111000080001000020000002003f67ffecd3fc000000124f001b6fde79d3fe000000011f = true := by decide +kernel
  have h78 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 62 64 0x1007f6fffefd7f0000000114f1007f7bffefd7f0000000114f002400120081000000002000b68c5b442d00000001005016284b1420000000033f007f7f7fbfd7d0000000100000000400020000000023f2007f6a7bffd7f0000000011f007fbdffdfd7e8000000100000000200010000000023f0042100421004000000020035ad6b5ad6b0000000100080210840108000000031f15007fbffddfd7e8000000113f2125001d1c0e8e07400000001006223f111d088000000023f33111440035ad6b4ad6b0000000100421084210040000000021f1000004000080000000002007fbbfff747f8000000124f007fbd7dafc7f8000000011f = true := by decide +kernel
  have h79 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 64 65 0x2111111005e9ffbd3d400000000114f10076ffffdfd700000000114f14007efbff7fd7a0000000113f007effbf7fd7a0000000100000000800040000000023f34007effdffbd760000000010f14006603a301d18000000010018fc4c7e0620000000023f005e9ff3d3d7600000001002060042c0080000000024f007effff3fd7a0000000100000000800040000000023f0076dffb4fd5a0000000100082004900240000000023f11007ebfd7ead7400000001000040200100a0000000020f31111112005e9ffbd39760000000114f111000c000180002000000030012f7fe5ed5c0000000124f11111340000842108420000000020006739ce71140000000121f0000002004008000000020002ffdffbd720000000120f0016fb878f9520000000011f = true := by decide +kernel
  have h80 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 65 67 0x1110079f7ff7ed780000000114f11007bf7bf7fd780000000114f0002000008010000000010079ffbff7d680000000020f2007bfffdbfd680000000100000002000100000000023f111007bdfff7ad780000000114f00020000c0000000000020019ffff3fd580000000124f0079f79fbed580000000011f1007d7fffbfd7c0000000114f1007dbfffbfd7c0000000114f0049302498124000000010034cf9b67c580000000023f0008010100020000000010075feeeffd5c0000000024f004008000000000000001003df7feffd7c0000000020f1007dffffafd7c0000000114f11007dfeffbdd7c0000000114f111007dffefbf55c0000000114f000000c018030000000020001ff3fe7d480000000120f007d3faeed5780000000011f = true := by decide +kernel
  have h81 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,37),(2,35)] 0 0 64 0x1400777feffdd700000000010f312130037bdfdefc700000000011f33111110027dd7eebd700000000011f1111230077f3ff9fd400000000011f111210067ff7ffbd700000000011f1112120037fff6ffd600000000014f11120073ffff7fd700000000014f111210000080040020000000020057f6ffb7d500000000021f131130077f7bfbdd500000000011f1001600b005000000000020061ff4ffa5700000000021f11311300376ffb7fd300000000011f110017f7ffbfd500000000011f11130007fb7fdbd600000000011f = true := by decide +kernel
  have h82 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,37),(2,35)] 0 64 71 0x11110004200004000000000030032dff75bd000000000024f31001759facfd400000000200402601300000000000021f110067ff7ffbd600000000011f1311130005002801400000000020050fec7f61700000000021f0016f7beffd700000000200600841000000000000020f = true := by decide +kernel
  have h83 : Free.Cover 36 ([(23,67),(3,37),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h81)).app ((Cheap.HC.of h82))) (Cheap.CC.zero (N := 36) (st := [(23,67),(3,37),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h84 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,37),(2,35)]) (mask := 0) (j := 67) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h83
  have h85 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 68 70 0x1000002000040000000002005efdfbff9400000000124f1005fdffbffd400000000114f000ac445628000000000100553aba9d5400000000023f0042a1611090000000001001d5e9eaf4400000000023f111005ff7fbf6d400000000114f1005ffffbff9400000000114f005edeffb79400000000011f1006dfffdffd600000000114f11006fbfbdffd600000000114f006feff7ffd200000000100000008000400000000023f2000000080004000000002004ad324699200000000100252cd2964000000000033f111002ffff5fbd600000000114f112006fffddfdd200000000114f006daf7ef9d600000000011f = true := by decide +kernel
  have h86 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,37),(2,35)] 0 70 71 0x2000060003000000000001003f9dffced000000000023f003fffdeffc000000000100000020001000000000023f111002dd7f5aad000000000100022800450000000000024f1003ffff7fed000000000114f1000040000800000000002003fbff7f75000000000124f003ffdfeee5000000000011f = true := by decide +kernel
  have h87 : Free.Cover 36 ([(3,37),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app ((h5).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app ((h23).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app (((Cheap.HC.of h34)).app (((Cheap.HC.of h35)).app (((Cheap.HC.of h36)).app ((h41).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app ((h49).app (((Cheap.HC.of h50)).app (((Cheap.HC.of h51)).app (((Cheap.HC.of h52)).app ((h57).app (((Cheap.HC.of h58)).app (((Cheap.HC.of h59)).app (((Cheap.HC.of h60)).app (((Cheap.HC.of h61)).app (((Cheap.HC.of h62)).app (((Cheap.HC.of h63)).app (((Cheap.HC.of h64)).app ((h70).app (((Cheap.HC.of h71)).app (((Cheap.HC.of h72)).app (((Cheap.HC.of h73)).app (((Cheap.HC.of h74)).app (((Cheap.HC.of h75)).app (((Cheap.HC.of h76)).app (((Cheap.HC.of h77)).app (((Cheap.HC.of h78)).app (((Cheap.HC.of h79)).app (((Cheap.HC.of h80)).app ((h84).app (((Cheap.HC.of h85)).app ((Cheap.HC.of h86)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,37),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h87
  exact h87

theorem seed37 : checkOwnerSeed 36 37 = true :=
  Free.cover_seed r36 (by decide) top37

set_option maxHeartbeats 0 in
abbrev top38 : Free.Cover 36 (Cert.seedSt 36 38) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 0 3 0x0 = true := by decide +kernel
  have h2 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,38),(2,35)] 0 0 34 0x122000000000036fff7ffb0011f1131111000000000002001000802000000000035cbee5f70021f1113000000000037f3ff9ff0011f1111111000000000037fff7fff0214f11000000000003601a00d020000000000349fe4ff20021f1111113300000000003773fb9fd0011f12110000000000377dfbefd0011f110000000000000000020030000000000177fbb14f020000000000208040c100035f2113000000000027fb7fdbf0011f11000000000017dcbee570200000000002023411a00021f11000000000037effdffb0010f11110000000000377dfbefd0011f1111113000000000036b7f5bfa0011f = true := by decide +kernel
  have h3 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,3),(3,38),(2,35)] 0 34 71 0x6103081020000000000179efcf7e0021f11111111000000000027f93fc9f0011f11000000000020fd67eb302000000000013009804c0021f = true := by decide +kernel
  have h4 : Free.Cover 36 ([(23,3),(3,38),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h2)).app ((Cheap.HC.of h3))) (Cheap.CC.zero (N := 36) (st := [(23,3),(3,38),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h5 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,38),(2,35)]) (mask := 0) (j := 3) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h4
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 4 6 0x10000000001b3feffffd8114f0000000000010200c10020000000001b67dff3ed8023f1100000000000034201b1010000000001b789dfc4c8023f0000000001b3fe7f7fd8100000000000401008000024f2111000000000195fffabfd8014f10000000001b7febf7fd0100000000000000400008024f10000000001b7feffdfd8114f000000000120a0b4405810000000000975f4baf80023f10000000001b7fefff7d8114f0000000001b37d7b47d8011f10000000000a7ff7fffe8114f110000000000b6ff7fdfe8114f0000000000214b14e588100000000009634eb1a60023f10000000000b7bfdfffe8113f110000000000874447a2a010000000000303ab81d48023f0000000000b7f77ffee8100000000000008000100024f2110000000000b7ff7ef7e8114f1110000000000b7bf7ff7c8114f0000000000a63e7df7c8011f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 6 7 0x111000000000197fdfbff80114f110000000003b6fdfeffb8114f20000000002b7ff7fffb8113f510000000000b2191643201000000000205e6c1bc98024f10000000003b7fdffbfb8114f111000000000337fdeff7b8114f111000000000337fdeffdb8114f0000000001b6ff77b5b8011f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 7 8 0x10000000003b7fbffff00114f11110000000004004201210020000000003b1b9fcdc78023f1111210000000003b67dff3e78013f00000000040006000b0020000000003b7e9fff478023f10000000005030081814010000000002b4fd7a7e38023f211112000000000797dbefed70013f1111120000000005a316d18b681000000000214490a2400023f0000000003b56defef78011f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 8 10 0x1000000001bb7effffd80114f3000000001f37effffdf0114f210000000017b77bfffdf8113f000000001bb777effdf8100000000040080100000020f11000000000080002000301000000001f37ef9ff5c8023f000000001b3777bffdf8011f1000000000db7f7fffec0114f1000000000f97f7fffef8114f111000000000fb3e7fffcf8114f000000000bb7ddfffef8100000000040002000000023f25211230000000007b5ef7bdef0111f111000000000fb7f5fff6b8114f000000000d93dfdbf6f8011f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 10 11 0x5511550000000016b7bdef7b00311f111000000003f975fffebf8114f22000000002fb7f7dffbf8100000000100008000000023f000000002fb7f7fdfbf8100000000100008000000023f111000000003fb7cffff1f8114f1000000000fb7dffffaf8114f000000003787ff5df2f8011f = true := by decide +kernel
  have h11 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,11),(3,38),(2,35)] 0 0 19 0x15130000000077b7bffdf7e8011f000000006c03601a00d820000000013b49fe4f720021f000000004206103001802000000003db1efcf7678021f000000000110088004001000000007ea7f77fb3f8021f111000000001010828006201000000006fa77d3be1d8021f000000000090048020001000000003f27fb7fd3f8021f1000000000402a00200003000000001bb55fedf5f8020f00000000069534a9a4482000000000922cb5652b0021f111000000000397dcbee570200000000040022011208121f20000000000040028010010000000003b2ffd7f6b8021f110000000001b77ffbf7d8011f10000000000b557aaf5481000000000002a85402a0020f431000000000017feeff7f0111f = true := by decide +kernel
  have h12 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,11),(3,38),(2,35)] 0 19 42 0x489654b2a5802000000003521ab4d5240021f411313000000005eb6f7f7b7a0011f000000000000000100003000000007f33f3be77d020000000000040c408020030f4000000007f97fefff7f8011f000000000080048024001000000007f27fb7fd3f8021f000000001820c166033020000000067933e99f4c8021f1112230000000077b7bffdf7e8011f000000001084010842102000000006f33def7b5e8022f0000000002800400a0002000000007d37ebff57f8021f23123000000007e37f3ff97f8011f22000000007f37fbffd7f8011f12000000003881c40e207020000000047163af1d788021f22000000007fa7ff7ff3f8011f1111000000001fa4fd67e3382000000006003000000c0100000000001002801400031f = true := by decide +kernel
  have h13 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,11),(3,38),(2,35)] 0 42 71 0x4000000000000100100003000000003fb7e7fef000220f35000000006fb7fffef600314f0000000000000200100030000000077b7fdffe700221f0000000001000800400030000000062b735f9a7802000000001800c2061000031f = true := by decide +kernel
  have h14 : Free.Cover 36 ([(23,11),(3,38),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app ((Cheap.HC.of h13)))) (Cheap.CC.zero (N := 36) (st := [(23,11),(3,38),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h15 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,38),(2,35)]) (mask := 0) (j := 11) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h14
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 12 14 0x400001000000200000000bfb7feffc000120f000000005002014000002000000012fb5febfd000120f100000000080001000000200000001e7b6feffde00124f100000001fbb6ffffdf80114f000000008100102002003000000000801010000202000000017636eedfddd0134f511500000001bfb2f7ffdef8114f000000017fb7afffdff8100000000800040000000023f2200000000000200050000100000001f7b5fbfaddf8023f23000000017c87be67df30100000000823041180088023f000000006b33eb7fdff8011f00000000040480900000200000000dbb37f6fec00120f100000000ffb37fffeff8114f5100000000bfb79fffeff8113f0000000015078887c540100000000eab075782ab8023f5100000000bdb3deedef78100000000020401020080023f1000000001fb77fffedf8114f200000000dfb3bdefede8011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 14 16 0x1500000007efb3fffe7e00114f11100000007f9b3ff7f7fc0114f100000007ffa3ffff7ff8114f5100000001040002004100200000004fbb67dff3ef8023f00000005ffb6efff7ff8100000002000100000000023f441122300000003deb7bdef7bd8111f5200000005ffb6ffef7ff8113f200000007eda76def7bf8011f00000000000008010000300000001ffb7f7fe8000220f21100000003ff35fffebff0114f00000000040000100200100000003fbb77fefbdf8020f2200000002448122409120100000001ab36d5bf2ad8023f100000003ffb5fffebff8114f3330000000001a7fdffbfd0110f00000001fe3777febfd8011f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 16 18 0x400801000000020000001bbf37effdf800120f0000001bd6b7bded7b00300000004210042108400121f10000001ffea7fffdffe0114f00000017ffb3bffdfff8100000008000400000000023f0000000200000001002010000001dffb7f7fcffd8020f140000001fffa7ffe5fff8114f3000000007fa7fffdf7f8114f3000000003fa7fffdfbf8114f22310000000000a7ffddffe8114f0000001fb6b7b7edf168011f22130000000bef35b7befbd8100000004008200400020023f25130000000ffbb7ff76ffe8114f2220000000ffbb79ff6fbd0011f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 18 19 0x2308863188620030000001ce731ce739c00121f0000000304010200c10020000003cfbb67dfb3ef8023f0000000100200000801010000003eff97fbfb7fe8020f300000001ff97fffbdff8114f3330000000000b7dffbff58110f0000003fefb77bfbdfd8011f = true := by decide +kernel
  have h20 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,38),(2,35)] 1 9875891616694272 0x23161233a740000 = true := by decide +kernel
  have h21 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,38),(2,35)] 9875891616694272 := Cheap.CC.cast (Cheap.CC.of h20) (by decide)
  have h22 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,38),(2,35)] 9875891616694272 0 51 0x30000000300000821000030000007c7fb7f7d6f000220f0000001082104200400020000006f3da7bdf7b800120f0000000200000805000030000007ddfb7f7f2fc00220f455155550000007bd6b7bde77b00311f0000007ffeb7fff7ffe0114f0000007fff37fff7fff0114f0000000004000080001020000007ffb97ff77ffe8124f410000005fffb3fff77ff8114f4511330000007abf9657f3eaf8100000000402008040100024f0000000304010200c10020000007cfbb67df73ef8023f0000005fffa7bff7fff8100000020001000000000023f40000006fddb3b777eef8100000000220440801100020f52320000000002000100008020000005ff5a7faf7fd78023f0000007fffb7ffb7fff8114f0000007fffb7ffe7fff8114f11100000006ffb7dff77bf8114f33300000001fdb7bff7def8110f222223340000000005b7bff7fe78110f110000000003a7fff5ffb8114f222 = true := by decide +kernel
  have h23 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,38),(2,35)] 9875891616694272 51 71 0x1002004000000020000002ffdb7bff00000120f0000006fbfb7fef60000300000000400001000000220f00000003000008010000300000074ffb7f7f60000220f = true := by decide +kernel
  have h24 : Free.Cover 36 ([(23,19),(3,38),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h22)).app ((Cheap.HC.of h23))) h21
  have h25 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,38),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h24
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 20 21 0xf7bfb7feef0000300000000400001000000220f22130000000c8404420321001000000f373b1b9ecdcf8023f453000000dffbb77feffdf8010f000000dffbb75feffdf8100000020040080000200020f10000007fff37ffe7fff8114f22000000f7bfb55fe7fe78011f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 21 22 0x30000080000003000001bcffb7f7d80000220f000000400801000000002000001bdf7b6ffdfc000120f000000400801000000002000001bef7b6ffdfe000120f000000030000080100003000001fc7fb7f7def000220f000000400801000004002000001bff5b6ffdffbc0120f000001fffeb7ffdfffe0114f000000404801010024002000001bfb736fedfdbf0120f20000000080004000200020000015f3ea59f57cfa81000000a0411020881050033f000001bff7b6f7dffbf8100000040080100000400020f000000c0180300000c0020000013fe7b4ff9ff3f8120f51130000002ffeb5ffdbbff8114f22000001bc7c31f79bfe78011f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 22 23 0x80100200000000300000377efb5ffbf0000120f000001febfb7febfc000300000200400001002000220f0000008010020000000030000037f6fb5ffbff000120f30000008200000801000030000037ddfb7f7bedc00220f000000a0140280100a0030000035fe9b57faff5c0120f40000037fefb4ffbff7f8100000000100200000800020f40000000010020000080020000037fefb5efbff7f8120f000000000300002000083000003fffcb7fb9ffff0124f4330000007fefb5ffb7f7f8110f231300000000110000040080200000003eeb5dfbbb778120f2000003f65db6ebb5bdf8011f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 23 25 0x300000200400000002000200000dffafb7feffde00120f24441300000000020000080100300000defbda7bef7def8120f500000020000000100200200000fdffbb77eeffdf8020f5300000ffff7b7fcffffd8114f44000000040080100220402000005fbbf37ee7ddfb8120f2200000ffbef877c7fb7f8011f000000020000080000003000006fdffb7f7600000220f4000000010000080100003000007f4ffb7f77e0000220f32000001000004000010002000006ffdfb3ff7fec00120f4455155330000077bd6b7bd6f7b00311f222222000006f1d7a7ff7fc8f8011f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 25 27 0x300001000000008010000300002ffdffb7f3fec000220f4000009002024008090102000036fedf13fb7f6fe0120f44333000037feff87fbff7fe8110f44333000037feff977bff7fe8110f222200003fedff277bfadef8011f00001082000008010000300000f75ffb7f5fe0000220f00000f7bceb7bdef7a00100001084210040108400021f00001bff7fa6fdffbff0100000400801000004008020f00000400801000004008200001bff7fa7f9ffbff0120f222200001ff7efb6f9ff67b8011f = true := by decide +kernel
  have h31 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,38),(2,35)] 1 7196323959352328192 0x63de7a8365d400000 = true := by decide +kernel
  have h32 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,38),(2,35)] 7196323959352328192 := Cheap.CC.cast (Cheap.CC.of h31) (by decide)
  have h33 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,38),(2,35)] 7196323959352328192 0 71 0x3000000000000300006ffcffb7f6000000220f44000067fdffb7f7000000210f4400006bfdffb7f7800000210f00001002000000000000300006fddffb7f7fc0000220f00007dfebfb7f6ffc000300000200400001002000220f00001002000000010000300006ffd7fb7f7fef000120f00001002000000010000300006ffdfbb7f7feff80120f423300001000008000000020300002200400011022000200004df9be37e6fcdf80130f443300006ffdff97f7feffd8110f4433300000020040080100000200006fddfba777eefdd8120f200001012000040090120300006fedfdb3b7f6fed8120f54533300004000010020040000200002ff5feb757faff58120f553300000080100200400800200006f7defb5e7bef7d8120f4300000ff5feb7d5faff58100001002010020050080020f22222222222222222 = true := by decide +kernel
  have h34 : Free.Cover 36 ([(23,27),(3,38),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h33)) h32
  have h35 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,38),(2,35)]) (mask := 0) (j := 27) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h34
  have h36 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 28 29 0x10000200440000100000020000ddfbbf37eec00000120f20000100282800800000030000efdd7d37e7fc0000220f0000200400800002000020000dfebff37effc0000120f0000200400800002000030000dffbf737effdff00120f2130000210420000082100020000defbdf33ef7defb0120f3000020140280000a0100200005febfd33aff5feb8100008000000040000000030f2220000fd8ff533effe7ef8011f = true := by decide +kernel
  have h37 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 29 30 0x7bdef7b5c0000000200008421080200000000121f10000304200000800000030001cf3dff97d7f00000220f0000400001000004000020001bff7feb7dffb0000120f0000600c018010060000200019ff37e37cff9f000120f0000440881100204408030001bbf77aa7ddfbbf00120f0000400801000004008020001bff7fe97dffbff78120f330000400801000000000020001bff7feb3dffbff78120f20000000c0180100400c02000000f3fe37cfe9ff38120f433300000077feb7dff3ff78110f23000000020100080400a0300000005feb7d7faff58120f221000000000037dffffbf0114f0000ff777b93dfe2f7b0011f = true := by decide +kernel
  have h38 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 30 31 0x8010020000000000200017feffdb780000000120f1400008010020000000000200036fedfdb7b6000000120f00008010020000000000200037beffdb7bf800000120f00008010020000000000200037eeffdb7bfe00000120f00008010020000080000200037fef7db7bff7f000120f00019032060088190300300026fcdf1b737e6fc00120f300008110220400881000200037eefdd33bf77eef0120f300008010020000080000200037feffdb3bff7fef8120f230000001002000008000020000000ffdb7bff5fef8120f220001eaff7733bfbddfe8011f = true := by decide +kernel
  have h39 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 31 32 0x5edfd7d3777c00000200021002828008000000120f2000100a014020050000020002ff4febb57fae0000120f50000100280000001000030005eff56d3373fefe00200020008028404000000130f430000002004000010000020006ffdffba77feffdf8120f00018000000040000000300000030060000180300200067fcff9b33fe7fcf8130f453300007fdffbb777effdf8110f300000030020040180300200001fcff9b73de7fcf8120f243330000001ffbb77febfdf8110f2330000000001b77feffdd8110f0007fdefefa375bbfdd8011f = true := by decide +kernel
  have h40 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 32 33 0x2000200000800002000002000dfebff7b6ffc00000100000040000000000000030f000202404800012000002000dfdbdb7b6fedfc000120f000200400800002000002000dffbfb7b6ffdff800120f23000200400800002000002000dffbff7b2ffdffbf8120f4000200000800002004002000dffbff7b4ffdffbf8120f40005ffbff7b67fdffbf8100000040080000200400020f2330000001fe7b4ff9df3f8100000000100200400c00020f22000ffafd9fb07ff5dfb8011f = true := by decide +kernel
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 33 34 0x400801000000000002001bdf7fefb5fc000000120f2000000801000000000002001bef7fefb5fe000000120f222000002805000014000002000bfd6fafb5febe0000120f2000000801000004000002001bff7f6fb5ffbff000120f2000c0180100400c0180020013fe7fcfb1ff3fe400120f33000020841080104208002001bdf7bef31efbdf7b8120f40000008010000040080020003ff7fefb57fbff7f8120f220000000017b5ef7bdcf0100000000080010842108021f2001fc7ef1fb17fe7fd78011f = true := by decide +kernel
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 34 36 0x1001fffdfffb000000000114f21003ffbdfffb3ff800000114f30008010000000080000020037fef7dfb3ff7f0000120f30008010020000000000020037fefddfb3ff7fc000120f0008010020000080100020037feff5fb3ff7fe000120f13003fffdfdfb3ffff7c00114f20008010020000000100020017feffdfb1ff7feff8120f4332000002ffdfb3ff3feff8110f33112000001deffb3dfdf7bf8114f0000002020000400808030000005fdfb3fbf77f78124f11100000003ffb2ffff1ff8114f11100000000ffb3dfff6bf8114f21110000000007a3fffd7f78114f10000000000b3ffff7fe8114f001febf55fb1ff97ae68011f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 36 37 0x1003fff7fffa000000000114f000200a04004080000003007dbf5fbfa3f0000000124f007ffd5fffa3ffc000001000000a0000400000000024f23000044088100020400002005fbbd77ea7ddf80000120f23000024048080020200002005fdbf37f27edfd0000120f24002304208c01023040002005cfb9d73a67dcf8000120f2000004008000020040002000ffbff7fa6fdffbff0120f0000048000800012000030000037fff27ff6dfff8124f31120000007fdfa7fbf5ff78114f10000003fffa7fff9fff8114f1100000003ffa7fff5bff8114f1000000003fa7fffdfbf8114f10000000003a7fffdffb8114f110000000001a7fefdffd8114f003fbdd5ffa6ff73bb98011f = true := by decide +kernel
  have h44 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 37 39 0x1003ffeffff9000000000114f1005ffeffff9400000000114f00500a014000000000002002f75febf97f0000000120f234000088110200440880002003f77eef597bbf77e00120f3000008010000040080102003ff7feff87fbff7fe8120f000088100200440880102003f77eefd93bbf77ee8100000001000000000100030f2200000a0140000400801020007f5febf977aff5fe8120f0000080100000400801020003f7feff97bbff7fe8120f2000008010000040000102000017feff97f9ff7fe8120f232000000400801040080102000001bef796fbdf7be8120f100000000ff97fffbeff8114f2001f7ffbf7833cdfe7f8011f = true := by decide +kernel
  have h45 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,38),(2,35)] 1 2324285015731704094384 0x7dffef2b37db6edeb00 = true := by decide +kernel
  have h46 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,38),(2,35)] 2324285015731704094384 := Cheap.CC.cast (Cheap.CC.of h45) (by decide)
  have h47 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,38),(2,35)] 2324285015731704094384 0 71 0x1113006dfbfdff3780000000114f2000020040000100200002007fdffb7f37effdf000120f1001020040000110220002006fddfbbf37eefdd800120f230008210020001082100020077defbcf33ef7dee00120f000020040000100200002007fdffbfb37effdff80120f20000200400001002000020001dffbff37cffdffb0120f4500002004400011022000200001dfbbf37eafddfb0120f31000003ffff37ff6ffff0114f000000040000100200402000000fbff37efedffb0120f1110000000fff35ffeebff0114f5111111100000000ff275fedcbf0114f111000000000f37efeffcf0114f1000000000337ffefffb0114f = true := by decide +kernel
  have h48 : Free.Cover 36 ([(23,39),(3,38),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h47)) h46
  have h49 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,38),(2,35)]) (mask := 0) (j := 39) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h48
  have h50 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 40 41 0x220000600c0080300000002007f9f73fe37cff00000120f2000100080400a01400003007ebfd7fab75fe80000120f32343007faff5feb7d7fa0000100000002000008000000020f23300000208000001042080200001df7beb7dcfbdf60120f2007bf757feb7f5ffbfe0011f = true := by decide +kernel
  have h51 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 41 42 0x221007deffffdb7c0000000114f233007f7eeffdb7bfe00000110f2233000200400801000800002007d7faff5b6bfd60000120f3000000100000400801002007f7feffcb7bff7fec0120f00008010000040080100300017feffdb79ff7fec0120f00008010000040080100300007feffdb7aff7fec0120f52000001fffdb7fedfff40113f0000000080001040020030000007f7db7efb7fdc0124f10000001ffdb7ffbdffc0114f211100000003fdb77fbfafc0114f1000000007db7ffbff7c0114f1000000000100002000003000000000cb7ff9ffec0124f0065feaffcb7cfd536c0011f = true := by decide +kernel
  have h52 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 42 43 0x20000a0001000028000002007f5dffebb7fd400000124f2334007eff5ffbb77fe00000110f23344007effdf7bb77feff000110f3344007effdfbbb77feff800110f000100200000801002002007effdfebb77feffc00120f000100a0100280500a0030000ff5febb55faff580120f151000000fffab7ff4fff80114f10000000ffbb7ff7eff80114f00000003dab7bdef3b80300000000210042108400121f00000000dab7bdef6b80300000000210042108400121f006ffd772bb7dfeeaf80011f = true := by decide +kernel
  have h53 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,38),(2,35)] 1 1620459136479180168960 0x57d86357113dc51f000 = true := by decide +kernel
  have h54 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,38),(2,35)] 1620459136479180168960 := Cheap.CC.cast (Cheap.CC.of h53) (by decide)
  have h55 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,38),(2,35)] 1620459136479180168960 0 61 0x34001202004001000000002006df9bfb7b6fe800000120f23334007dfebff7b6ffc00000110f23334007dffaff7b6ffde0000110f22000200400001002000002007dffbf77b6ffdff000120f3000200000001002004002007dffbfd7b6ffdff800120f4000200400001002000002007dffbff736ffdffb00120f24000280400201402801003007d7faff596bfd7fa00120f24000240480101202000002003dbfb7f6b2dfdbfb00120f000200400001002004002001dffbff7b4ffdffb00120f3130002080100000420840020005f7bef7967bdf7b00120f300020841102304608c0030001f73ee794bb9f7300120f00000421000210842100300001bdef7b5ed7bde00121f5500000108b6845f422f003000000e74133a099d000123f5000000fff7b7feefff00114f0000002100021084210030000005ef7b5ef73de00121f50000001ff7b7ffddff00213f100000007f7b7feff7f00114f00000001000210842100300000002f7b5ef7b9e00121f41111300000000d6b5ad6b5a00300000000210042108400221f = true := by decide +kernel
  have h56 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,38),(2,35)] 1620459136479180168960 61 71 0x33005dffbff7b400000000110f22 = true := by decide +kernel
  have h57 : Free.Cover 36 ([(23,43),(3,38),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h55)).app ((Cheap.HC.of h56))) h54
  have h58 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,38),(2,35)]) (mask := 0) (j := 43) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h57
  have h59 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 44 45 0x2313007bbf7fefb5f8000000110f23000000804002014000002006bfd7fafb5fe800000120f224000400800002000008002007bff7febb5ffbff600120f20004088100220040880020003f77eef957bbf7600120f0000008000020040080020003ff7fefb5bfbff600120f3000000a0040280500a0020000ff5febb55faff400120f0000100a828404010000300006ff56d33f3fefe00220f000000ffafb7feefde00300000000400001002000220f0000000200842108420030000003def33def3bc00121f003fbcefebb717ebfe00011f = true := by decide +kernel
  have h60 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 45 46 0x2222000a0140080500a0000020075feafd7b2ff5e0000120f400088110020440081000200777eef9db3bf77e800120f0008010000040080100020077feffdf33ff7fec00120f0008010000000080100020037feffdfb3ff7fec00120f2300020100080500a0140020005febfd7b27f5fe800120f200003dff9fb7faffdc00300000200400001000000220f000001ff9fb7febfdc00300000200400001002000220f000000000004008010002000000ffdfb3ff6fec00120f20000000000040080100020000000fdfb3ff7eec00120f007df1ef9f327ba6fc00011f = true := by decide +kernel
  have h61 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 46 47 0x222223001020040080110200002006fddf9bf37eefdc000120f3344006ffdff3fb7feffd000110f30067fcff9eb3fe7fc800100180100200401803000020f200000a0100200500a00020003f5febf97baff5800120f000000020000080d00003000000fdbfb7f7e2f800220f0000004008010120200020000003fb7b6fed7d800120f500000003bfb7fffbb800313f400000001bfb7feffd800310f0077b3dd3eb5bfe79800011f = true := by decide +kernel
  have h62 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 47 48 0x23334005febff7fa7fc000000110f23334005ffbf77fa7fdff0000110f334002000200410821000002005efbdd7ba77def8000120f4002004000010000040002005ffbff77a7fdffb000120f3344005ffbff7fa7fdffb000110f32002020040090120200002001fcbf97f23e5fcb000100001002000000014000030f000005002014020050002000002ff5fa3fd7fa000120f000000000010020040002000001ff7fa7fddfb000120f0000000002104208400020000000f7da7bdf6b000120f007def7577a3ff5ef000011f = true := by decide +kernel
  have h63 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 48 49 0x2233400000c008030040000002001ff3be7f87f9f80000120f3000008000020040080002003ff7fe7f97fbff6000120f33000088100200440880002003f77eedd97bbf76000120f3000008000020040080002003ff7fefd97fbff6000120f33344003ff7feff87fbff6000110f00000c0080300600c0002000ff3fe7f86f9ff2000120f40000280400a0140080003000057faff17e3fd6000120f4000000080020240480003000003f6fe97dbbb6000120f00000000002004000000200000006ff97fbff6000120f007edfbe5da6f7bf6000011f = true := by decide +kernel
  have h64 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 49 50 0x3006feffdffb600000000110f22000100200000801000001007effddfbb77fefc000020f334000000801002080100003007bef7defa5f7bec000120f352001002004000010000002000fedfdbfb5f6fec000120f000000000000080100003000007fdffb7f77ec000220f000000000000080100003000000fdffb7f7eec000220f006fbefdfba5ff6fc000011f = true := by decide +kernel
  have h65 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 50 51 0x2233005feffbffb77e000000114f0040280100a0140000003003fd7daff17ebfc0000120f334000000080180200600003007f9ff37e37cff98000120f3007fcff9f737e7fc8000100003002000018030000020f340040200100a0140200002003fd7fafb17ebfd0000120f50018230040841182000020067dcfb9f13ee7d8000120f10000200000001002000020003dffbff37affd8000120f3000000000080100200002000000fbff37efed8000120f00000002000008010000300000039ffb7f7fa8000220f007b6fdb7397beeb8000011f = true := by decide +kernel
  have h66 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,38),(2,35)] 1 226822107698429952 0x325d581549200000 = true := by decide +kernel
  have h67 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,38),(2,35)] 226822107698429952 := Cheap.CC.cast (Cheap.CC.of h66) (by decide)
  have h68 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,38),(2,35)] 226822107698429952 0 66 0x22222334007faff7feb7de000000110f2334007fbbf7feb7df800000110f4000440001102200000002007bbf77eeb5dfb00000120f000040000100200000002007fbfb7feb7dff80000120f4000040000100200000002007fbfe7feb7dffa0000120f3455000080100300200000002007f3fe5fcb79ff30000120f3003fb7f6de97dbfb0000100404001012024040000020f000200400001002000001007dffb7f7b6ffdf0000020f007fbff7fcb7dffb0000100004000010020040000020f001042004100210400002006fbdf7be97defb0000120f3442007fbff7fea7dffb0000110f4003f3fe7fcb39ff3000010000c010030060080000020f52000040010120240000002001fb7f6fe95dbfb0000120f0000400001002004000020007bff7feb75ffb0000120f0000480101200404000020001b7f6fe97dbfb0000120f00001002000000010000300006ff5ffb7f7fe0000220f00001402000008010000300000bf5ffb7f5fe0000220f3300000080110220440000200000177eeb5df9b0000120f00000077bfb7fef70000300000000400001000000220f00000000010020000000200000037feb7dffb0000120f3 = true := by decide +kernel
  have h69 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,38),(2,35)] 226822107698429952 66 71 0x2222000040801102000000002007bbf77eeb580000000120f = true := by decide +kernel
  have h70 : Free.Cover 36 ([(23,51),(3,38),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h68)).app ((Cheap.HC.of h69))) h67
  have h71 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,38),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h70
  have h72 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 52 53 0x80000200400000002007d7feffdb780000000120f1007ffeefffb5ffe00000114f007f7febfdb7bff60000100008000020040080000020f3344007f7feefdb7bff60000110f3007f7fef7db7bff60000100000000020040080000020f0003bb81d580eee000001007c446e2237111e0000023f1000180200200c01800002007e7fcff9373fe60000120f3400088100200440080000200777eefdd93bf760000120f34007dfeea7717fbfc0000011f = true := by decide +kernel
  have h73 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 53 55 0x22324007d7faff5b6bfd00000100008010020040080000020f3114002ffd17fc83ff400000100100288012400b00000023f007fffbfff37fff80000114f2000000000801002000002000007bff7b6ff580000120f0057ffbff537ef780000011f222324000100010420801000002003ef7d6fb977bec0000120f5000140080500801400002007ebfd3fab75fe80000120f210009010020048090000020076fedfdb337f6c0000120f3144007effdffba77fec0000110f00003042002020000000300004f9dff97d7fc0000220f002bffd3fe27f7fc0000011f = true := by decide +kernel
  have h74 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 55 56 0x22333007bef7fefb5fe000000110f3114007f7d7fefa7fdc00000114f0008010000040080000010077fe7fdfb3ff700000020f331120009080480024200000020056776b3bb59df00000023f444000c010030040000000020073fe7fcf91ff300000120f0000304200200800000030001cf3dff97d7f00000220f00001042000008000000300000f3dffb7f5f00000220f006eed7fdb97ddf00000011f = true := by decide +kernel
  have h75 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 56 57 0x2223300002004008410000000200779efbdf33e8000000120f111000020000420008000002007fdc9ffb93ff400000124f3311114400777c7eef97dde00000114f31340077febfdfb3ff600000110f321111444007bdef3bda77bc00000111f000010000000080000001007feefdffb7f7e00000020f20001d880e800762000001007e267f13b789c00000023f0000400821042080000020007bef7deb35f600000120f2000fbc39f3b73fe00000011f = true := by decide +kernel
  have h76 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 57 58 0x11003dfdffbfb000000000114f007fddffffb7fc000000114f007fedffffb7fe000000114f314006ffdbfbfb7fec00000110f007ffdefffb7ffc00000114f14007ffdfdfeb7ff400000113f007ffdffeeb7ff400000100000000010000800000023f450000204200200800000030007cdbdff9757c00000220f003fcdadefb77fc00000011f = true := by decide +kernel
  have h77 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 58 59 0x1007fbbffff37f8000000114f11007ffabfff37ff800000114f31000060001000180000001005f9befcfb7e7800000023f1007ffafff717ff800000100000100002000000000024f000001000020000000002007ffafffd17ff800000100000000008000000000034f1000080001000020000002007f7bffef17fd800000124f000020048090120000002000fdbfb7f26ed800000120f00000042002028000000300000bbdff97d6800000220f007fbaffd596fe800000011f = true := by decide +kernel
  have h78 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 59 60 0x2221007fd7fffeb7fc000000114f111007fd3fffab7ff000000114f1007ff6fffeb7ff000000114f3111003ff777feb6ff000000114f14007ff7bffbb7fd000000113f1007ff79ffeb7ff000000100000000010000000000024f000080000200400000001007f77effdb7bf000000020f000040000100200000001007fb7f7feb7df000000020f007ff7fefbb7fd000000100000000040002000000023f002880140002200000002005777ebbfb5df000000023f000200400001000000001007df7bff7b6ff000000020f2007ff7fffbb7fd000000113f11007ff7effeb5ff000000114f114007ff7effea5ff000000114f000004018030060000002001ff3fe7f85f9000000120f000000010020040000002000ff7feff96fb000000120f30000000100000400000020007f7feff977b000000120f000005ffbfb7fe000000300000200400000000000220f0017d206b2a47e000000011f = true := by decide +kernel
  have h79 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 60 62 0x1084210800000002007bdef7bda700000000121f3111003fddf7fbb6fc000000114f007fdffbefb7f4000000100000000100008000000023f000201000080800000003000004000200000000002007ddafefd377c000000033f007fdfffafb7f4000000100000000100008000000023f2007fdfffefb7f4000000113f007f5fffeab7fc000000100008000140000000000024f3000008050020140000002001fd7faff15e8000000120f00000004008010000000200005ffbff37e4000000120f007bddfaaeb5f4000000011f1007fcffffdb7fc000000114f00000400020000000000200150b888585420000001006ae0757832bc000000033f22003aa81d5406aa0000001004447e22bb114000000023f0008010000040000000010077eeffdfb3fe000000020f007feffdf7b7f6000000100000002000008000000020f1007feffffda7fe000000114f200000042000008000000300000fbdffb7f4000000220f007fcffd57a3fc000000011f = true := by decide +kernel
  have h80 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 62 64 0x2000008000400000000002006412120911000000001001b65cdf2a6f0000000033f000020000080100000002007f5ffbff37e0000000020f007f7fff3fb7d0000000100000000400020000000023f31000060801000100000001005f1f6fcfb7e0000000023f1112005f7ffbeeb770000000114f1114002020041400800000003005e5febcb9570000000124f1003f7fffefb3f0000000114f00000010020040000000200017feffdb790000000120f006f7fdb5e93d0000000011f14007fbdffdfb7e8000000113f007fbf7fdfb7e8000000100000000200010000000023f007fbffddfb7e8000000100000000200010000000023f00688b340592200000001001734cbba25d8000000023f11007fbbfff737f8000000114f311114006f3ffde7a7b8000000114f007fbd7dbf27f8000000011f = true := by decide +kernel
  have h81 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 64 65 0x111007ee7ffdeb7e0000000114f002000100000000000002004896244b122000000010016694bb4a5c0000000033f000040000100200000001007ebff7feb7c0000000020f2007effff7fb7a0000000113f1000040000800000000002007ebfffd7a7e0000000124f111003efbffdf33e0000000114f0000002004008000000020000ffdffbb740000000120f007eef777fa3c0000000011f = true := by decide +kernel
  have h82 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 65 66 0x1110010100202004000000020064effcbdb780000000124f1007dbfffbfb7c0000000114f111005df76bbfa540000000100200084001080000000024f007dfbfeffb740000000100000001000080000000023f14007dfdfeffb740000000113f007dffbeffb740000000100000001000080000000023f21112003dfb5ffda7c0000000013f21000000400020000000002005dff2fff97c0000000023f20075703ab81540000000100088fc447a200000000023f007dfffe7fb740000000100000001000080000000023f111007cfbbf9f37c0000000100000400008000000000024f007dd6ffb297c0000000100002900452000000000024f10018100302004000000030065effcbd3780000000124f1111114003d3ff7a7b2c0000000114f007cb18e5733c0000000011f = true := by decide +kernel
  have h83 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 66 67 0x2000120001000000002005b466dab368000000010000a980548000000000033f004916248b120000000010032e95b74a580000000023f21005bfff37fb700000000100200004000080000000024f1007bffff7bb780000000114f007bdfbded9680000000100002042102100000000023f2114007bffef7f9580000000114f007bef57f89780000000011f = true := by decide +kernel
  have h84 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,38),(2,35)] 0 0 62 0x1110077dfbefdb700000000011f1120002001000800000000030075f7efbf3500000000021f120077fbffdfb600000000011f1120077ff7fffa700000000014f1110062193543270000000020015e6c2bc9000000000024f1110020040000100000000030057fbff7fa700000000020f220077f7ffbfb500000000011f0002001000800000000030010ec874433000000002006513689b0400000000031f1212120057faffd7b600000000011f1113110012fcd7e63700000000200450228110000000000021f3100777ffbff9700000000011f0076effdffa700000000200011002000000000000020f10037e5fddfb300000000200001a02000000000000020f110017f7ffbfb500000000011f42410006fbf7dfb600000000011f = true := by decide +kernel
  have h85 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,38),(2,35)] 0 62 71 0x140037fdffefb000000000011f110012fcd7e6b400000000200450228110000000000021f110067ff7ffbb600000000011f00722ffdbfb70000000020001d002400000000000020f3100645f72fb970000000020010a085042000000000021f100644f2279130000000020012b0d586a400000000021f1100401000020100000000300376ff7edb600000000024f00008406203100000000200773bf9df8600000000021f = true := by decide +kernel
  have h86 : Free.Cover 36 ([(23,67),(3,38),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h84)).app ((Cheap.HC.of h85))) (Cheap.CC.zero (N := 36) (st := [(23,67),(3,38),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h87 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,38),(2,35)]) (mask := 0) (j := 67) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h86
  have h88 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 68 70 0x111005fbbfbf7b400000000114f120008000400000000000020057feebff3400000000023f1005fffafffb400000000113f1005fffedffb400000000113f1005fffefefb400000000113f21005ffffbfbb400000000114f1005ffffbfdb400000000114f005ffabde1b400000000011f1004ffffdffb400000000114f112002618d30c200000000010049a52cd29600000000023f20020001000000000000020047ffe3efb00000000010008000c000600000000033f006ffff7f7b200000000100000008000400000000023f2111006efffddf3600000000114f3006ffffdffa600000000114f004ffd7fe32600000000011f = true := by decide +kernel
  have h89 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,38),(2,35)] 0 70 71 0x1001ffff7ffb000000000114f003f7fdfffa000000000100000020001000000000023f003ffbdfffa000000000100000020001000000000023f2003fffdbffa000000000100000020001000000000023f2001f79fbefb000000000011f = true := by decide +kernel
  have h90 : Free.Cover 36 ([(3,38),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app ((h5).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app ((h15).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app (((Cheap.HC.of h19)).app ((h25).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app ((h35).app (((Cheap.HC.of h36)).app (((Cheap.HC.of h37)).app (((Cheap.HC.of h38)).app (((Cheap.HC.of h39)).app (((Cheap.HC.of h40)).app (((Cheap.HC.of h41)).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app (((Cheap.HC.of h44)).app ((h49).app (((Cheap.HC.of h50)).app (((Cheap.HC.of h51)).app (((Cheap.HC.of h52)).app ((h58).app (((Cheap.HC.of h59)).app (((Cheap.HC.of h60)).app (((Cheap.HC.of h61)).app (((Cheap.HC.of h62)).app (((Cheap.HC.of h63)).app (((Cheap.HC.of h64)).app (((Cheap.HC.of h65)).app ((h71).app (((Cheap.HC.of h72)).app (((Cheap.HC.of h73)).app (((Cheap.HC.of h74)).app (((Cheap.HC.of h75)).app (((Cheap.HC.of h76)).app (((Cheap.HC.of h77)).app (((Cheap.HC.of h78)).app (((Cheap.HC.of h79)).app (((Cheap.HC.of h80)).app (((Cheap.HC.of h81)).app (((Cheap.HC.of h82)).app (((Cheap.HC.of h83)).app ((h87).app (((Cheap.HC.of h88)).app ((Cheap.HC.of h89))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,38),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h90
  exact h90

theorem seed38 : checkOwnerSeed 36 38 = true :=
  Free.cover_seed r36 (by decide) top38

set_option maxHeartbeats 0 in
abbrev top39 : Free.Cover 36 (Cert.seedSt 36 39) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 0 6 0x1000000000175feffffd0114f1000000000176feffffd0114f000000000015580aec00100000000016227f513d0023f1000000000177f6ffffd0114f1000000000177ffafffd0113f1000000000177fefbffd0114f1000000000177fefeffd0114f1000000000177fefffdd0114f00000000017477eafdd0011f21000000000077df7fffe0114f000000000003ab81ddc01000000000074447e2220023f1000000000077ff7bffe0114f0000000000151f888fc01000000000062e0757020023f00000000001396494b20100000000006469b634c0023f1000000000077ff7fffa0114f0000000000778ff97fa0011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 6 8 0x1000000000767fbffff70114f1000000000775fbffff70114f000000000776faffff50100000000000005000020024f000000000577faffff70100000000020001000000023f2000000000777dbfdfb70100000000000024000400024f000000000777dbffdb70100000000000024000400024f000000000764fbeddf70011f11000000000373fdff7fb0114f20000000002777f7fffb0100000000010000800000023f000000000277fd7fffb0100000000010000800000023f1000000000377fdf7ffb0114f000000000277ff7fefb0100000000010000800000023f11000000000377fdfefbb0114f0000000003727df7ebb0011f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 8 9 0x100082000003000000000a77f7dffe80124f111000000000f3377f7eef0100000000000080001000024f000000000052000900101000000000f25ffd6fee0023f1000000000f57f7f3fef0100000000002000040000024f11000000000a223d111e801000000000155c0eae070023f1000000000f77f7fdfef0114f1000000000b76fdfa7ef0100000000040102008000023f511111000000000b71fdfcbef0113f111000000000d77f7bfeef0114f111131000000000135ef7bded0111f000000000b73ffd0aed0011f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 9 11 0x5111000000001f67dbfffb70114f000000002e055702bb80100000000117288fd4070023f220000000025249296494010000000018536c69b230023f2000000002f77f7effbf0100000000100008000000023f111000000001f779ffff1f0114f000000003f67de6ff9f0011f1000000001f77e7fffdf0114f5110000000014140a0e05201000000000a63f531f890023f1210000000015110a8885401000000000262f17578b0023f51000000000302818440c010000000014757a7abd30023f1000000001f77efffedf0114f1000000000377effffdb0114f1000000000177effffdd0114f000000001f77f7bced90011f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 11 12 0x20400400003000000007d57bffbf7c0124f1000000000010c00210003000000007f473ff9e7f0124f000000005f73bbfff770100000000200044000080024f5211112000000003d75defee770013f000000005f77effbf7f0100000000200010000000023f11000000007f77bfef77f0114f111000000007f779fffe3f0114f1000000001f77bffff5f0114f2000000007d53fefb65e0011f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 12 13 0x5000000007f77ffbfe000213f000000000800c1100800300000000f3773eefe780124f1111000000000120002400003000000008000300006002000000007e074fd8e9f0134f5130000000000068000c000200000000df617bff2f70124f11000000007f634ffde9f0100000000801090020200024f511100000000ad7575bfeeb0100000000120002400040024f00000000bf76dfffeff0100000000400020000000023f200000000a4035201a9001000000001b748dfe46f0023f22000000009000480024001000000006b77b5ffcaf0023f00000000bf77dfefeff0100000000400020000000023f100000000ff777ff7eff0114f100000000fe577fd8eff0100000000012080240000024f100000000ff777fffaff0114f111200000000004100080000200000000fb367f77cfe0124f1000000003f777fffebf0114f1000000000120802400003000000000e577fdaeef0124f000000007b20dde58af0011f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 13 15 0x2100000003ff65ffffbff0114f4531133300000001ef735ef7bde0111f511000000002874047e0a301000000035703ab8195c0023f4000000037f67f5ffbff0100000000001002000000020f5112000000037f75effebdf0114f00000003fe6767febff0011f5211111000000017c45be67df30100000000011000880040023f51000000017f773fffdff0113f4000000013f67dcff9ff0100000000801003004000020f51000000017f77bbffdff0113f51000000001526089305401000000016a51b56cdab0023f000000017f77bfdfdff0100000000800040000000023f331113000000000735ef7bde70111f200000001ff7559dfdf60011f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 15 16 0x6bf77feff4000300000000400001002000220f100000007fb73ffff7f80114f100000007fd73ffff7fc0114f200000007df73f3ff7f70100000000200404000080024f000000018c63188631801000000067314e7394e70021f11100000007ff63fff97ff0114f100000007ff73fffe7ff0114f200000006f977e7ba7df0011f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 16 17 0x50000000000001002000030000000bbf77effc8000220f50000000400001002000030000000b3f77effcf000220f0000000400001002000030000000bbf77effcf800220f0000000010000200000030000000feb77fdfeff80124f22231133300000007bd637bdef7b0111f2511120000000bbf55dfeeeff0113f51200000007ff76ffeedff0114f00000003ff77fffebff0114f20000000b3b73dfeebef0011f = true := by decide +kernel
  have h10 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 17 19 0x210420800000200000037de73df7b0000120f0000000000001002000030000003bff77eff98000220f0000003bce77bdeb7a00300000004210042108400221f51130000003ff717fefbffd0114f50000002fff777ffbfff0113f0000002fe777f1fbf9f010000001018000c000600023f0000000001200020000030000003ffe57ffd3fff0124f22200000033ef377df3fec0011f10000001fdf67fffdfc00114f0000001084210840100030000000f6b56f7bdee00121f210000001ffb67fffdff80114f10000001fff47fffdfff0114f00000017ff72fffdfff0100000008000400000000023f2130000001bff77affdffb0110f00000017ff73effdfff0100000008000400000000023f1100000007ff67ffed7ff0114f20000001fc356affd7fe0011f = true := by decide +kernel
  have h11 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,39),(2,35)] 1 20365647472197632 0x485a72cf3380000 = true := by decide +kernel
  have h12 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,39),(2,35)] 20365647472197632 := Cheap.CC.cast (Cheap.CC.of h11) (by decide)
  have h13 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,39),(2,35)] 20365647472197632 0 71 0x30000000002004000000020000006ffd77bff60000120f0000000000001002000030000007bff77eff58000220f0000007dbf77fef7c000300000000400001000000220f0000001202404801000020000006cfd37b7f6e000120f0000007f3f77fef7d000300000000400001002000220f0000003fd577feb6fc003000000400a0001410000224f50000007ffb37fff7ff80114f445311330000003dee73def7bde0111f10000007ffd33ffb7fff0100000000020000400000024f0000004008000020040010000003ff776ffd7fbf0020f525111330000007d9f76cff767f0013f0000005fff67eff7fff0100000020001000000000023f5130000007ffb37ff77ffe0114f41120000006fff35ffb7bff0114f10000003fff37fff3fff0114f33300000003fd77bff7bef0110f2300000000ff37fff7eff0114f222223000000000337fff7ffb0114f22 = true := by decide +kernel
  have h14 : Free.Cover 36 ([(23,19),(3,39),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h13)) h12
  have h15 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,39),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h14
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 20 22 0x14028050080000020000009fd772ff5c0000120f2000000024000480009003000000001000020000402000001fdae77b5dff6a0134f23000000408811020040002000001bf7764fddfbbf0120f451133000000000300000000002000001f77c76ef9fddf0124f10000007ffe77ffd7fff0114f2222000001df7e71ff977e30011f000000bfbf77fee80000300000000400001000000220f000000efbf77feee0000300000000400001000000220f0000000c0800140200003000000f3b777ebedf800220f000000ffff37ffeffff0114f000000ffff75ffeffff0114f510000001fff07efc7ffe01000000a0005000280010023f1000000000777fbefff70114f2000000afbf35efefff60011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 22 24 0x1002004000000002000006dfdf73ff7c0000120f000001002004000000003000006fddf73ff7fc000120f000001040004100210003000006fbdf73ef7dec00120f5000007fff977ff7fffc0114f53000007fffb67ff7fffe0114f000000400800002004001000007bff776ff5ffbf0020f0000018030060040180020000067fcf71fe3fe7f0120f2333000000001f73ff7febf0110f2000007dddd66fe7fbbb0011f000001fdbf77febfc000300000200400001000000220f4000002feff77ffbfe000213f5000003fff977ffbfff80114f43000002ffff77dfbfffd0113f5113000003fff977fd3fffe0114f2222000003fcfb77ddbe6df0011f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 24 25 0x200400000000000200000cffbf77fee00000120f00000220440080100000200000dd7bb777eef0000120f5300000ffbff77eefd8000210f00000200400000000000200000dfdbf77feffc000120f254300000dbfaf77feffde00310f244300000dffbf67feffdff0110f4500000dfbbf73eefddfb0100000000400010022040020f44300000dffbf77beffdff0110f222200000ef1ef43beffe6e0011f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 25 26 0x40000100000003000017fbff77ed000000220f300000400801000000000300001bf77f67fdff0000120f00000400801000004000200001bff3f67fdffb800120f00000400801000004000300001bff7b67fdffbf80120f400000000801000004000200001bff7e67fdffbfe0120f451300001dffef37fdf7ffb0114f3300000408810020004000200001bf77e67ddfbbf70120f41200000040881000004400200001bbf7766dddfbbf0120f31000000108200000841002000000ef7d67bde7bef0120f333000000007f67fdffaff0110f2000017d7ba27ddefeef0011f = true := by decide +kernel
  have h20 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 26 27 0x8010020000000002000037deff57fbfc0000120f00002004000010120000300001febff77ebec0000220f000008010020000080002000037febf57fbff7800120f433000037f6fe53dbfb7f60100000009012020048000020f000037feff56fbff7fe0100000801002000008010020f440000000180300200c0102000033fe7f47d9ff3fe0120f53000007ffdf77fb7fff70114f2200003fcfbf72db7fdbf0011f = true := by decide +kernel
  have h21 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 27 28 0x6dffbf77f6000000300000200400000000000220f00002014000010100000300005fcbff77e7ec0000220f3400000002004000010000200006ffddf37f7fefc00120f400000002004000010000200006ffdfd37f7feffc0120f00003006004010030060300000200400001002000200004df9be37e6fcdf80130f4433300006ffdff27f7feffd0110f543200000010024040080020200002fedfd37b3f6fed0120f2200000002104200410020200000005ef35f7be77d0120f2222222222200006fd7dc67f3fe0000011f = true := by decide +kernel
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 28 29 0x330000fdbfbf77eef80000300000000400001000000220f0000200400220022000030000dffaff55efdde000220f24430000200008010020044030000dfbbf676efddfba0120f44330000dffbff77cffdffb0110f222220000dfbefc77cf9f3fd0011f = true := by decide +kernel
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 29 30 0x140001df7bff55cfd00000200002004000210000000120f330000420841000100200020001bdf7ba77defbdf00120f424330001bff7fe57dffbff70110f300019ff3fe73cff9ff3010000600c0100100200c0020f30000400801000004000020001bff7fe76dffbff70120f00000008010000040080200003ff7fe77dbfbff70120f3300000028050080100200200001fd7fa775debfd70120f35130000000efd77dfbefbf0114f213000000000377dffefbb0114f0001ff7ffb52d9fedfb0011f = true := by decide +kernel
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 30 31 0x10000808012020000000020003776fed75bf000000120f4140000100400000000000030003cefbbf77afe00000220f300008100220400880000200037ecfdd73bf740000120f100008210020001080000200037de7bd77bef70000120f2300018020060080080000200027fcf79773fe7f000120f2000280400a0100280000200017fafb576bfd7f800120f000040010300000000003000088180020240c81002000337e6f4579bf37e00130f223000000000077bffff7e0114f0003f6d73777bfedffe0011f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 31 32 0x30000082104200000000020004f7defb5740000000120f00010020040000000000200067fdffb7770000000120f0001002004000000000020006bfdffb7778000000120f0001002004000000000020006cfdbfb776e000000100002004000010000000030f0007cdfbbf776fc00000200003004400010000000120f230001002204400811000020006efddeb3777eefc00120f330001042084100200400020006fbdf79677defbdc0120f330000042084100200400020000fbdf7b676defbdf0120f2222200052dffed776ffbb3d0011f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 32 33 0xfd99bcd76ef800000200002224300010000000100000040020000000000030f1000200400000002000002000dffbbf776ffdf8000120f3000240480900200400002000dbfb6f676dfdbe000120f422000200000c00803004002000cff9fd3767fcff800120f44233000dffbff756ffdffbf0110f2211131000000000176febfdf90114f000ffbfadf56fff7dfb0011f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 33 34 0x1402805000010000002000bf57faf75fe000000120f2000400821040084000002001bef3def35f7b80000120f32000404009000024040002001bfb7d6f65fdbf8000120f000440881100204408002001bbf77ae75dfbbf000120f000400801000004008002001bff7fee75ffbff7e0120f42000000001000004008002001bff7fef35ffbff7f0120f4300020040180100600c0020019ff3fe764ff9ff3f0120f22111110000000007755fffab70114f001ff7bdbe25ffef7f70011f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 34 36 0xd01a034028000000020032ee5fcb717e000000120f20000010020000080000020037fedfdf73ff7c0000120f300088000220040880000200377eefdd73bf760000120f2330008010020000000100020037defb5f73ef7de000100000004000010000000030f30018030020000100300020027fcff9f73fe7fc800120f323330037feffdd73ff7fefc0110f43220007feffdf737f7feff0110f44333322220000f7bdef73cef7bde0111f222332000000ffdf73ff6feff0110f2311111000000000a73ff5f7ee0114f003fefcf3d736ccfdef0011f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 36 37 0x1110077ff5fff6300000000114f1114007fbf5ff763f8000000114f002004008000020000002005ff9ff7f67fdc00000120f130048020900412008000030000001000020000400020037fd64ff24dff58000134f002004008000020040002005ffbff3f67fdffb800120f200200c0180200600c0002001ff3fe5f47f9ff3c00120f002004008000020040002005ffbff7d67fdffbfc0120f000000800000000200002007fff7ffe67fffdffe0124f0000040080000200400020007fbff7f677dffbff0120f43320000044088210720e4002000001be3746f85f1be0120f10000003fff67fff9fff0114f100000003ff67fffdbff0114f111000000003f27fff5fbf0114f0077bdfd9c677f7bbbf0011f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 37 38 0x111007bfe7fff4780000000114f1007f7effff57f0000000114f240048010120040080000020037f6dedf53fb7c0000120f234004008400801042000002003df7baf756fbdf0000120f2000008010000040080002003ff7feef57fbff7e00120f420000080000000400800020003f7feff57bbff7fe0120f32000008000000040000102000007feff57faff7fe0120f0000003fff57fffbfff0114f5111000000000100102102002000000005e57ebdaf570124f000000000401084210802000000000b56f7bdee70121f1000000000157fffbffd0114f007b7fdbef57befbf6d0011f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 38 40 0x1005ffdffff3400000000114f1007efdffff37e0000000114f11111133006f6bdef735ee000000111f30008110220040080000020077eedddf33f77c0000120f13007ffdf7ff37fff70000114f314000080100000080900002007f6fedfd37b7f6c000120f25007ffdff7f37fff7f000114f420008010220040081102020017eefddf31f77eefd0120f300000042080108210420200000fbdf736f5defbd0120f432000000020020040100302000001fcff17f3de7fc0120f10000000fff37fff6fff0114f511200000003fb37ff77bfe0114f100000000ff37fff7eff0114f005eefd57f35fddeaff0011f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 40 41 0x1007bf7fffe7780000000114f2004210842000400000002003daf7bde77b8000000121f31007f9df3fe77cfc00000100002008000030000000020f240000410820042080000020077bed7de73df780000120f244000044088010200400002005fbbf75e67ddfbbc00120f20000400800002004000020007bff7fe775ffbff60120f2220000404808010004000030001bfb7f676dfdbfb60120f000048190220640c81803000037e6fc5793f37e60120f35000017fffe77fddfffe0114f0000000420004210842020000003bde77bdeb7bc0121f100000003fe77ffdfbfe0114f1000000001e77ffdffde0114f000000000000202004003000000000277dfdffba0124f007abddfde7755fbbda0011f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 41 42 0x2222233007f5f6bfd77aff0000010000a004000040000000020f2334007f7feffd77bff60000110f223004088110000440880002003f77eefc57bbf77ec0120f322003f5febfd73aff5fe8010000a0040000400a0040020f00008010000040080100300017feffd779ff7fec0120f22000000300400c0180200200007fcff97737e7fcc0120f000001084010840108402000000f7bd677bdef780121f000000008000104002003000000077d77efbf7dc0124f00000000000080401000300000003fd777fbfafc0124f0032ef2f7c73c7df3fc0011f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 42 43 0x33006effdffb7600000000110f23007ecfdbfb776e000000100012024000010000000020f3334007eff5ffb777fe00000110f235007fdffffb37ff7fff80114f333331555550077bdef7b56f7bdef00111f3333313555550017bdef7b54f7bdef00111f43000000000000801002002000effdffb767feffd80120f34000000000002004000003000000a0901082104a0020000fb5f6b655dafb580130f333131122000001ef7b56f79def00111f00000002890451a08a0030000000d7273ae5e7580124f000000000021084210803000000007b56f7bde700121f1000000000000400008003000000000377bf7ff700124f006eef7f7b14dfdef700011f = true := by decide +kernel
  have h35 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,39),(2,35)] 1 137105953684836955904 0x76eba327537ddb7000 = true := by decide +kernel
  have h36 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,39),(2,35)] 137105953684836955904 := Cheap.CC.cast (Cheap.CC.of h35) (by decide)
  have h37 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,39),(2,35)] 137105953684836955904 0 71 0x2131005dbfffb77400000000114f22333007d7fbff776f0000000110f2222254002204400000022040002005dfbbf7766fddfb000120f444000a014020040020000020075febf9772ff5fe800120f000200400001002004003007dffbff376ffdffb00120f35007ddfbbf676efddfb00100022004000110020400020f3001202404000012024002000dfdbfb774fedfdb00120f320002000000010000040020005ffbff7767fdffb00120f422000201c0200700c0180030001fe3fc770bf1fe300120f200000040000100200000300007fbff776f7dffb00120f000000210042108421003000001def735ef5bde00121f10000001ff777fefdff00114f000000008000110002003000000037777eeffbd00124f000000000042108421003000000007735ef7bd600121f = true := by decide +kernel
  have h38 : Free.Cover 36 ([(23,43),(3,39),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h37)) h36
  have h39 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,39),(2,35)]) (mask := 0) (j := 43) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h38
  have h40 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 44 45 0x33003bff7fef7000000000110f2333007bfb7fef75ff800000110f222300080180200600c0000020073fe7bcf71ff3f8000120f3344007bff7f6f75ffbff000110f3000000800002004008002007bff7fef55ffbff600120f2000c0180200600c0100020003fe7fcf70ff3fe600120f320004008200420841000020003ef7def3577bef600120f00002f7bce77b9ef7a00300001084210042108400221f300000000000200400800200001f7fef75fdbff600120f0000000200042108420030000003def73def3bc00121f003df99b6f5679fbfe00011f = true := by decide +kernel
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 45 46 0x330077feffdf7300000000110f233007efbffdf77fb800000114f33340077fedfdf73ff7c0000110f23333454540077defb5f73ef7de000110f30077defbdd73ef7dec00100082004000410821000020f3300024108090420a4140020005beb7d672df5be800120f0000010000040080100020001feffdf73df7fec00120f3555515200000f7bde77bcef7800311f0000037bde77bdaf7800300000084010042108400221f0000000100002400040030000007edf77dbf7f800124f50000001fdf77ffbdfc00213f00000000040004800000300000003db77fb7fbc00124f1000000001f77fbfff800114f0073fbdb5d76deb5b800011f = true := by decide +kernel
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 46 48 0x22233344005ffbff3f67fdffb000110f230000fdff3f77eeffd000300000000400001002000220f100000c0100100600c0002000073fe7f47f1ff3000120f0000000c0800140200003000001f37777ebddf000220f000000073f77feff5000300000000400001002000220f007f6fdf3f73e7df7000011f223344006ffdffbd77feffd800110f0018030020040180300020007fcff9f71fe7fc800120f0002024008010120200020001fdbfb776bedfd800120f0000020000000100200020000fdffbf77eeffd800120f000000ffbf77feefd800300000000000001002000220f007df7ffbd75afeff800011f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 48 50 0x222334007feefdff37f7e00000110f245000110200440080000002007eefcdfb3777ee0000120f3454007feff9ff37f7fe8000110f5000010000040000100002007feffcff37f7fec000120f34006ffffdf777bfffc000114f2000005fdbf77fe7fc000300000200400001000000120f0000000010420841000020000001def35f7bcc000120f0000000000400800000030000000dff37f7fec000120f007d9e68f767ff7cc000011f220008000000002000000020007fffeff76dfffe000124f0000180200600c01800020007e7fcff1773fe6000120f5000008200400841080002000077defb5773ef6000120f5000008100220040880002000017eefd57b9f76000120f000001febf77febfc000300000200400001002000220f00000008012024048000200000076fe57dbf36000120f007fdbfeff7675b7e000011f = true := by decide +kernel
  have h44 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 50 51 0x2222344007fdff9ff77effd8000110f000200400001002000001007dffbbf776ffdf8000020f344000200400801002000002007ddfbbf736efdd8000120f23440000010020040080000020003defbdf73af7d8000120f00000dfbbf77feff8000300000200400000000000220f3007e7cf9f717befd8000011f = true := by decide +kernel
  have h45 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,39),(2,35)] 1 131213682183110656 0x1d22a26143200000 = true := by decide +kernel
  have h46 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,39),(2,35)] 131213682183110656 := Cheap.CC.cast (Cheap.CC.of h45) (by decide)
  have h47 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,39),(2,35)] 131213682183110656 0 58 0x334007fbdf7fe77dfc00000110f240000410021042080000020077bed7de73df780000120f3444007fbff3fe77dffb0000110f004048000120240400003003fb7f6fe57dbfb0000120f3440008010021042000000020077bef75e73df7b0000120f3007f3fe7bc779ff300001000080100300600c0000020f000400800002004000001007bff77ef75ffbf0000020f000100200000801000001007effd7fb777fef0000020f344007fbff7fe77dffb0000110f004803010021200c000030037fcf6ff16dff30000124f2000040000100200000002007fbff7fe67dffb0000120f000040000100200400002000fbff7fe76dffb0000120f0000400001002004000020007bff7fe775ffb0000120f530002404009002020000020001bfb7f6769fdb0000120f0000400001000004000020001bff7fe77dffb0000120f300001ff3ff26adf90000200000000005040000000100000004000110060000030f00000004000010020000300000ff3ff77eefd0000220f000000040051500600003000007f3ff26af790000220f3500000010010060040000200000067fc779ff30000120f00000037bf77fefb0000300000000400001000000220f3 = true := by decide +kernel
  have h48 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,39),(2,35)] 131213682183110656 58 71 0x2222222223113343007bdef7bd6778000000111f222 = true := by decide +kernel
  have h49 : Free.Cover 36 ([(23,51),(3,39),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h47)).app ((Cheap.HC.of h48))) h46
  have h50 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,39),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h49
  have h51 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 52 53 0x2244000280400a00400000002007d7f2ff576bfd00000120f3350000c0080100200800002007f3fe5fc779ff20000120f007f7fefbd77bff60000100008000020040080000020f3244007b7f6fed75bfb60000100008000020040080000020f3000080000000400800002000f7feffd76bff60000120f500000080120200480000200003f6fed75bbb60000120f00000000020040080000300001feffd77bdf60000120f006dff6daf76f9fe0000011f = true := by decide +kernel
  have h52 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 53 54 0x223145007eff5ffb777fe00000110f2445004100010420000000002003ef7cefb577bec0000120f4000300400c01802000002007cff9ff1767fcc0000120f242000500801402004000002003aff5feb717fac0000120f200000000040080100000200003fdffb777bec0000120f30073ff4ffc73f1fc0000011f = true := by decide +kernel
  have h53 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 54 55 0x222007fffbeff57ffe80000100000000002000100000023f000400800002004000001007bff3fef75ffb80000020f344007dffbff776ffd80000010f000100200000801000001007eff9ffb777fe80000020f2354000080000a01402000002003d7faff572bfd00000120f0000000008010020000020001ffbff776dfd80000120f0000200400000000000030000dfbbff77eff80000220f00002014000010100000300005fabff77e7e80000220f000000000801002000002000003bff776ff980000120f0033ffbee173c7b80000011f = true := by decide +kernel
  have h54 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 55 56 0x3006fff7fff6600000000114f000c010030060000000020073f67fcf71ff000000120f2340004010030040080000020073fe5fcf71ff300000120f3134007bff6fef75ffb00000110f1007fff77ff67fff00000114f34005bfb7f2f65fdb00000100200400901202000000020f344007bff7fef75ffb00000010f3211425007bf77dfb36fdd00000013f007fff7ffd37ffd00000100000000004000200000023f1007fff7fff27fff00000114f000400001002004000002003bff7fef71ffb00000120f50000000010000040000020001ff7fef75dfb00000120f0000000400001000000030000007bff77efe00000220f006ff747a933dfe00000011f = true := by decide +kernel
  have h55 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 56 57 0x22220008000020040080000020077fedfdf73ff600000120f4007ffefdff77ffa00000113f231440077feffdf63ff600000110f0000080120240480000020003f6fedf53bb600000120f0000000020040080000020001feffdf73df600000120f005b3eddf7679fe00000011f = true := by decide +kernel
  have h56 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 57 58 0x20008001084210800000030077bdef7b56f0000000121f331111350021004210042100000030056b5ad6b52d6000000121f40042108421004200000020035ad4b5a56b5800000100084010842108000000031f007ffdfefe77ff400000100000000010000800000023f006ffdff3f77fec00000100100000400001000000020f34006ffdffbf77fec00000010f11121000004000200010000003007fd1ffe977f4c00000023f007ffdfffa77ff400000100000000010000800000023f1007ffdffff27ffc00000114f0000100240400900000020007edfdbf3776c00000120f0000100240400900000020001edfdbf37d6c00000120f00000020440081000000200003ddfbb777ac00000120f003fb5de2b675bc00000011f = true := by decide +kernel
  have h57 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 58 59 0x20000000100000001007fdbfbff77ef800000020f12007ffbffdd77fe800000113f331113222006f7bdef635ef000000111f000fcbfbbf76ef800000200003004400010000000120f00000000801002000000200003bff7f67f9800000120f000009ffbf77fe800000300000200400000000000220f007ffbfbde76fa800000011f = true := by decide +kernel
  have h58 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 59 60 0x21007ef7fffe77e0000000114f111007f77dffe73f0000000114f111007fb5fffe37f8000000114f1007ff5fffe77ff000000114f111007ff67ffe57ff000000114f007ff7fdfb77fd000000100000000040002000000023f24000864710c062100000010075938eb371d6000000024f003ff7fefb57fb000000100400001002004000000020f311111144000421084010840000003005294a5294252000000100210042100421000000031f007ff7fffe77ff000000114f001002014020050000002000ff5febf55fa000000120f0000000100200400000020003f7feff57bb000000120f3003e357db875bd000000011f = true := by decide +kernel
  have h59 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 60 62 0x401084210840000002007bcef7bd6778000000121f514007d8dbec6776000000010000520039001c000000023f2007fdfffeb77f4000000100000000100008000000023f007fcfbefb77fc000000011f2000080001200020000002007f67ffed77fc000000124f50077eedddf33f6000000100080102204400000000020f007fefff7777fa000000100000000080004000000023f1007befff7c77ee000000100040000800010000000024f0008010220400000000020037cef9df33e6000000100002004000018000000030f0000200400000000000030000cffbff77ee000000220f00000042084100000000200006fbdf736f6000000120f003fe7df7e73e6000000011f = true := by decide +kernel
  have h60 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 62 63 0x21007ebffff777e0000000114f111007fb3fff677f8000000114f0035a458d225680000001004a1ba52d5290000000023f0065ad32c611680000001001a12cd296690000000023f000000100802000000002007fbfeff765f8000000124f0000200c0800100000003000f9ff3f776e8000000220f400002008080010000000300079ff3f77768000000220f0000bdffbf77e8000000300000200400000000000220f003ebbfdef6668000000011f = true := by decide +kernel
  have h61 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 63 65 0x111007eb7ffde77e0000000114f1007ef7f7de77e0000000100000800010000000000024f001cb34a592720000000100624cb1a650c0000000023f2005016680b34000000001002ee9977443a0000000023f1007effffdb77e0000000114f2007ebff37b37e0000000011f1007b7fffef7780000000114f11007f7dffef37f0000000114f2004402220111000000001003b7d5dfe26f0000000023f21111140074171a0b1500000000100096804f40270000000023f007f7ffbbf77d0000000100000000400020000000023f114007f7fdfef53f0000000114f00000421084210000000200017bdef735c0000000121f007b7d5bff57d0000000011f = true := by decide +kernel
  have h62 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 65 66 0x111006cffff9f7600000000114f1007cffffbf77c0000000114f1007df7ffbf77c0000000114f11006c031601130000000010011f8c9fc64c0000000023f214007dfffe7f7740000000113f007dfffebf7740000000100000001000080000000023f110034649a124500000000100491b658d32c0000000023f1007dffffbf37c0000000114f1007dffffbf57c0000000114f3000040080900000000002000dbfb7f676c0000000120f006cf7cf1f16c0000000011f = true := by decide +kernel
  have h63 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 66 67 0x11111003bfed77f5000000000114f1006bffff7f7600000000114f111110071fbbe7f7780000000114f1007affff7f7780000000114f14003bded77f5280000000100400108802100000000024f1007bf7ff7f7780000000114f000021084210800000002007bdaf7bd6700000000121f000100000400800000001007affdffb7700000000020f1007bfffd7f7780000000114f007bfffdbf7680000000100000002000100000000023f0030e4985244000000001004b1b678d3380000000023f214007a7fef4f7580000000100010000a00000000000024f2214007bf6fdfb7680000000113f11114003a7ec74e5080000000100418108302100000000024f1111110079f77f3e6780000000114f000052008a400000000020003adff753700000000124f0028d3dd8a6700000000011f = true := by decide +kernel
  have h64 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,39),(2,35)] 0 0 64 0x1100040400900000000000300717bff2f7700000000024f11312320076eff77f3300000000011f311120067f77fbb7500000000011f11111114210004000001010000000030071bef7fe7600000000020f111220077efff7f7300000000011f1321120073fbdfde7600000000011f210037fdffef7700000000011f1210067ff7ffb7700000000011f1113100004002001000000000300773ff9ff4700000000021f311130076bff5ff2700000000011f10033dffafa7300000000200042004050000000000020f44110015f7efbf7500000000011f1 = true := by decide +kernel
  have h65 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,39),(2,35)] 0 64 71 0x111130037bdfdef6000000000011f110004000480100000000030053ff7a7f6400000000024f13113140067d77ebb7400000000011f1110021004210040000000040052f7bdef7300000000022f1111111111100221000020000000000300418579302700000000024f11111111440071ebcf5e7200000000011f1 = true := by decide +kernel
  have h66 : Free.Cover 36 ([(23,67),(3,39),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h64)).app ((Cheap.HC.of h65))) (Cheap.CC.zero (N := 36) (st := [(23,67),(3,39),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h67 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,39),(2,35)]) (mask := 0) (j := 67) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h66
  have h68 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 68 70 0x10057fffbff7400000000114f005ee7bdef7000000000100010842100400000000021f1005ffb7bff6400000000100000080001000000000024f005efafbdf7400000000100010404200000000000024f000331019820000000001005ccebe675400000000023f005fffefff7400000000113f005fdffbdb7400000000100002004040000000000024f1005fffefef7400000000113f1005ffffbf77400000000114f131110008421084200000000020016b5ad6b5000000000121f0057eaafc77000000000011f11004ffff9ff7400000000114f006ffbf7ff7200000000100000008000400000000023f20022f1117820000000001004d0eae875600000000023f0025a650d320000000001004a59ad2c5600000000023f006dfffdbb7600000000100020002400000000000024f004ffb3dfb7600000000011f = true := by decide +kernel
  have h69 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,39),(2,35)] 0 70 71 0x1110039fff7bf7000000000114f1003efff7ff7000000000114f1003fbff7ff7000000000114f003fdfdfff6000000000100000020001000000000023f0032c4996a40000000001000d2b66953000000000023f003fd7f7fb7000000000100002008040000000000024f11000080004100000000001003f7d7fbe3000000000023f100000c000600000000001003fd3ffe97000000000023f111003efff7df6000000000114f003a85ffef6000000000011f = true := by decide +kernel
  have h70 : Free.Cover 36 ([(3,39),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app (((Cheap.HC.of h9)).app (((Cheap.HC.of h10)).app ((h15).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app (((Cheap.HC.of h19)).app (((Cheap.HC.of h20)).app (((Cheap.HC.of h21)).app (((Cheap.HC.of h22)).app (((Cheap.HC.of h23)).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app (((Cheap.HC.of h34)).app ((h39).app (((Cheap.HC.of h40)).app (((Cheap.HC.of h41)).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app (((Cheap.HC.of h44)).app ((h50).app (((Cheap.HC.of h51)).app (((Cheap.HC.of h52)).app (((Cheap.HC.of h53)).app (((Cheap.HC.of h54)).app (((Cheap.HC.of h55)).app (((Cheap.HC.of h56)).app (((Cheap.HC.of h57)).app (((Cheap.HC.of h58)).app (((Cheap.HC.of h59)).app (((Cheap.HC.of h60)).app (((Cheap.HC.of h61)).app (((Cheap.HC.of h62)).app (((Cheap.HC.of h63)).app ((h67).app (((Cheap.HC.of h68)).app ((Cheap.HC.of h69)))))))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,39),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h70
  exact h70

theorem seed39 : checkOwnerSeed 36 39 = true :=
  Free.cover_seed r36 (by decide) top39

set_option maxHeartbeats 0 in
abbrev top40 : Free.Cover 36 (Cert.seedSt 36 40) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 0 7 0x80004000203000000000056fa2ffd00100000000022005900280033f000000000096244b522010000000002615bb4ad80023f10000000002f7df7fffa0113f0000000002e075703ba01000000000017888fc400023f000000000275fde7bfa0100000000008202104000024f10000000002f7ff7effa0113f10000000002f7fdffefa0114f1110000000002f5fdffbba0114f0000000002f65df6eba0011f110000000000800040400030000000000737fbdbfc0023f2000000000077ffbfffc0113f0000000000008200410030000000000f77dfbbec0023f000000000077feefbfc0100000000008001100000024f000000000077ffbfdfc0100000000008000400000023f110000000000f7fedffbc0114f0000000000f77fbb9bc0011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 7 9 0x2000000000af7edfffee0100000000040002000000023f2000000000400020000002000000000af7fdeffee0123f000000000af7fdff7ee0100000000040002000000023f1000000000ef7f7fffce0114f10000000006f7f7fffe60114f000000000ef3efcf7c60011f0000000000210842100030000000002d6f7bdef00121f0000000006e5f9fdff20100000000001006020040024f20000000000110008800030000000004e6fef77f60023f1251110000000002c7fde7fe60013f0000000004f7feff7f60100000000020001000000023f1000000000480dec06f603000000000277013f8000023f10000000006f7fbfffb60114f0000000002f5feef6b60011f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 9 11 0x41133000000001af7bdef7b80311f1111000000002e77ddfffba0114f21000000003ef3dffffbe0114f2000000000ee6075703a01000000003011f888f840023f1000000001ef7dffff9e0114f000000003a63ff5ff9e0011f1000000000ef7effffc00114f1000000001e77effffde0114f0000000016f7fafffde0100000000080004000000023f000000000082400120201000000001e75bfbeddc0023f000000000400020001003000000000214b10a588010000000018e34cf1a460033f1000000001ef7efffbde0114f111000000000ed7effbfce0114f000000000e77febbbce0011f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 11 12 0x5ef7bdef7000300000000000042108400121f111000000001000020000403000000004ad7b97ef720100000000240000010080034f000000000006000300002000000005a312d18b68010000000024c092e44160033f511000000004010400830001000000001ee78ff3c7e0023f000000003000080004003000000000402828141401000000004af5657eb2a0033f000000000242002100802000000007cb5fedef760023f000000005ef7efdff7e0100000000200010000000023f11000000007ef7bffe77e0114f1000000007ef7bfffd7e0114f11000000000ef7b7fff6e0114f110000000006f7bfdff760114f10000000002f7bffff7a0114f000000005ed78edf5620011f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 12 13 0x1080020000300000000fce77ffdefc0124f200000000000480008000300000000fed37fff6fe0124f100000000fee77fffefe0114f00000000fef377ff6fe0100000000000480008000024f241000000008045c022e0401000000003eb21f5d0fa0023f00000000440222010100300000000baf5ddfaeee0123f00000000fc87f57befe0011f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 13 14 0x1000000008200106000003000000007cf6ef9fc000224f551111300000000240084a010803000000014a76695fcd20124f00000000088301104020300000001f654feef9fc0124f21000000017ef3bfffdfe0113f000000017ef73fffdfe0100000000800040000000023f000000008002000100003000000016af5b5fadae010000000014000a040500033f5000000006000100018003000000019ef7cffbc7e0023f00000001108180c0c460300000000ee76773f1b80023f11300000000480020001200300000001b677dbbfcdc0023f11000000006cc034601b201000000019217c98fc4c0023f000000017ef7bfdfdfe0100000000800040000000023f000000017ef7bfefdfe0100000000800040000000023f00000000400508008100300000001bef2f7fe5ee0124f4511111200000000f6b5ef7b5ee0111f11000000000051000a00003000000001ca6ffb5dde0124f0000000000421084010030000000006b5ef7bde60121f00000000fe5311ce5d60011f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 14 16 0x6bef7feff4000300000000400001002000120f000000010020040000002000000067ed7fbff7000120f000000000055000a2000300000007fca2fff55fc0124f2100000007fef3ff7f7fe0114f00000001002024040080300000006fed7dbbb7f60120f5100000005fef6ffdf7fe0113f51100000000faf3ff7f6fe0114f22000000067cf7ef1f6dc0011f000000008010020000003000000017ee7fdff8000120f00000000400208000000300000003aef5f7ffbe00124f00000002108421080200300000001ea73def7bd80121f200000002fef77fffbfe0113f00000002004000010020100000001feb7f7febfc0020f00000003feb5ff77bfe0100000000004200080000024f5112000000037ef5effbbde0114f200000001eaf7777bbfa0011f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 16 18 0x4500000017bef7fefd0000310f0000000400a01400800020000001afe57ebfd6000120f0000000004100080000030000001ff2e7ff7dff00124f00000001c220a19070c010000001e3cd71e6d8f20023f0000001ffee7fdfdffe0100000000001000000000024f0000000080101000020030000001f7ee7efbdfde0124f00000000081001000020300000001f6e7fefddfc0124f00000016f6f7bdbddfe0011f00000008421084200800300000007b8e77bdef780121f0000000400008000100030000000bfe777ffeefe0124f0000000bdeb4efdef7e0100000004204210200800023f0000000bfef5dffeffe0100000004000200000000023f0000000bfef5ff7effe0100000004000200000000023f510000000bfef5ffdeffe0113f20000000ffa76df5effa0011f = true := by decide +kernel
  have h9 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 18 19 0x50000001ffef7ff780000213f20000002108421080210030000001ef2b5ef7bde80121f0000002efe757fbbbfc0100000011008080404020023f0000002d689634cb5a6010000001296614b30a580023f00000024c09240c9306010000001b3e659f32cf80023f50000001ffed7fff9ffe0114f220000001feaf55ff9ff80011f = true := by decide +kernel
  have h10 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,40),(2,35)] 1 32868804132462592 0x74c600d281e0000 = true := by decide +kernel
  have h11 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,40),(2,35)] 32868804132462592 := Cheap.CC.cast (Cheap.CC.of h10) (by decide)
  have h12 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,40),(2,35)] 32868804132462592 0 43 0x400020000030000007ffe37ffd7ffe0124f0000007ffeb7fff7ffe0114f0000000200404000080020000007dfe97bff7f7e0124f0000004210842100420030000003dee63def7bde0121f2212300000000104008200400300000005ce82e74173a0100000072003100948040033f0000005ffee5fff7ffe0100000020001000000000023f0000002b24d49262c9203000000004000200010002000000549a224d9526c0033f0000005ffee7dff7ffe0100000020001000000000023f0000005ffee7f7f7ffe0100000020001000000000023f4100000008000400020000200000005ce82e34173a0100000052306118b48c40033f10000007ffeb7fef7ffe0114f50000007ffeb7ffb7ffe0114f50000007ffeb7ffd7ffe0114f10000007ffeb7ffe7ffe0114f0000000008400100002030000003ff6b7fef3ffc0124f0000001dee73def5bde0100000002108421004200021f33300000000fcf7bff7eee0110f2222222 = true := by decide +kernel
  have h13 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,40),(2,35)] 32868804132462592 43 71 0x77bef7fef70000300000000400001000000220f0000001002004000000020000006dfcf7bff7c000120f0000001402805002000020000006afc77aff5e000120f0000007bdef7bde77800300000004000042108400121f00000008004100002000300000077eeb6fff7de00124f2313111330000003de673def7bd00111f = true := by decide +kernel
  have h14 : Free.Cover 36 ([(23,19),(3,40),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h12)).app ((Cheap.HC.of h13))) h11
  have h15 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,40),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h14
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 20 21 0xbfbef7fee80000300000000400001000000220f000000101082020040003000000efae75fdefb800124f5113000000ffec77fdefff80114f000000000080000400003000000fffe57ffebffe0124f000000041200090104801000000fbecf5f6eefb60023f551000000bffe77ffaeffe0114f10000000ffe77ffeeffe0114f331130000000002f75febfd60110f000000bfbcd5ffaeff60011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 21 22 0x80002200000003000000f7fef5dfc00000220f000000400801000000002000001b7f6f6ffdf0000120f000000600c018010000020000019f72f67fcff000120f000001084210840108003000000f79ce77bdef400121f000001084210840108003000000f7b8e77bdef780121f000001fffeb7ffdfffe0114f000000109002120042403000000040000800010002000001eb6ef16ddfada0134f453000001bff6f6ffdffbe0010f000001fffef7fedfffe0114f000001fffef7ff5fffe0114f2000000f75ab2fe5ffee0011f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 22 23 0x20000008410821002000020000037b6e75efbdf000120f5000003fffce7ffbfffe0114f513000002fffe77dfbfffc0113f553000002bffc57eeafff40100000040022001100080023f1000003fffcf7febfffe0114f413000000010600200004003000003eef8f5df3fbbe0124f0000000042c0081801003000001ffbc37f787fee0124f000000018c631886318020000000e7294e738ce60121f222000003fe7ee7ce1ef8e0011f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 23 25 0xd7fbef7fef00000300000200400000000000220f200000000020000400000300000ffff4f7febfff00124f44300000100200400801000300000cff9e73fe7fcfe0120f40000020140000400a0002000005febed7faff5fe0120f2200000f7bf657fefff5e0011f000000080000200000003000005f7fef7df400000220f000001002004000000002000006bfdef3ff780000120f000000080002200c00003000007f5fef5df73c000220f4000005ffeef7ff7ffe00113f5000007fffab7ff7fffe0114f4000001713e27c4789f0030000060ec0c03b0760e0120f43000005fffef3ff7fffa0113f0000018030040040180020000067fcef1ff3fe7e0120f2000000002004000010003000000001ef3ff7febe0120f000005bdeea1ff7f7be0011f = true := by decide +kernel
  have h20 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 25 26 0x8000220000000300001f77fef5ddf00000220f24444133300000f7bdaf7bdef7b80311f444300001aff5ea3fd7fafe0100000400001400804000020f444300001bff7ee7f5ffbfe0110f000004008010000040002000003ff7ee7fd7fbfe0120f53000001ffeef7fddfffa0114f2200001f77fab7f55febe0011f = true := by decide +kernel
  have h21 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 26 27 0x1dffbef7f8000000300000200400000000000220f24513000037ffdcf7fbdfff40114f4000027fcfe17f3fe7fc0100001003006008018020020f4000037fefed77bff7fe0100000001002000008000020f000008010020000080003000037fefed7bbff7fe0120f4432000037fefed7ebff7fe0110f53000003ffdef7fbbfff60114f32300000000fed7fbff5fe0110f00001feffc772bbfdfe0011f = true := by decide +kernel
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 27 28 0x10020040000000002000067fdfeb7f7000000120f00007cffbef7f6e00000300000200400001000000220f3300001000004000000000200006ffdfeb7f7fec000120f00001002004000010000300006ffdf6b7f7feff00120f400000002004000010020200006ffdfe37f7feffc0120f4400000002024040090120200006fedfc97b7f6fec0120f300001102200400811020300006efddeb3b77eefc0120f4300001000004000000020200006ffdfeb7e7feffc0120f0000000a0040200500a0300000ff5feb7d6faff40120f000000220440801102203000007ddfab7776efdc0120f222222222223330000000006b7f7feff40110f22000076ddf657a62e0000011f = true := by decide +kernel
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 28 29 0x200400800000000020000cffbfe77ee000000120f0000200400800000000020000dbfbfe77ef800000120f40000000800012000000030000bfb7fef6cff80000220f0000200400800002000020000dffafe77effde000120f40000bdffaca7eeffdfc0300000200505001002000220f440000080400a00402804020000d7fafe47ebfd7fa0120f4000060080080200600c0300009ff3fe774ff9ff20120f40000080100a0040280402000017fafe57e9fd7fa0120f40000000080900202404030000003b7e67edf9bfa0120f2230000000006f7effffd60114f0000ebbefce76dfb6f60011f = true := by decide +kernel
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 29 30 0x3400013ff7fef7d0000000210f340001bbf7fef7df800000110f0000400800020000000030001bf77fef5dff00000220f2430001bfe7fef7dffa0000110f2450001bff7bef7dffbf800110f0000400800000004000030001bff7def7dffbfc00120f4500000003800050000e0030000000400008000100020001dff87af70f7fe180134f2333000001f7fef7dfdbff60110f33200000007fef7dffaff60110f200017b6f9af7dedef7e0011f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 30 31 0x10020000000000200037feffcf7b0000000120f200008090120000400000200037e6fecf5bfa00000120f000280500a0100280000200017fa7f4f6bfd70000120f44000040080200200c0000300033fe7bcf79ff3f800120f200008010020000080100300037feff8f7bff7fe80120f00008010020000080100200037feffcd7bff7fee0120f300008110220400801100200037eefdcf1bf77eee0120f00008010020000080100300037feffcf73ff7fee0120f4000000080200200c0180300000fe7fcf79ef3fe60120f2200037ef7b2d53efdbfe0011f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 31 32 0x2434330006ffdfeaf77feffc00110f430000002004000000020020006ffdffaf57feffde0120f00000020040000100200300007fdffaf777effde0120f2130000000002f77feffda0110f20007fdffeef577fbff80011f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 32 33 0x400800000000002000dffbff6f6c0000000120f1000200600800800000002000cff9ff2f660000000120f000040080000200000003000200400800000000002000db7b7f6f6df000000130f3000210428850020000002000debbd76a6f5800000120f000a0140280400a0000020005febed6f2ff5fe000120f23000000000c00000002003000300600000801004002000cff9ff2b67fcff9e0130f30002004008000000040020005ffbff6f67fdffbe0120f43330000044000100200040020001fbbf76e6dddfbbe0120f222222000cf3fedeb65de6f7a0011f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 33 34 0x234000408811020000000002001bf57eeed5fb800000120f001402805000014000002000bfd3faef5feb80000120f000400801000004008002001bff7faef5ffbff000120f2230000008010100240480020000007f6ee5fdafb7e0120f3000000007ef5ffffb7e0114f2001ff5bfbef5fecff760011f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 34 36 0x20000010020000000000020037eeffdef3fe000000120f1000c018020020080000020033fa7fcef1ff000000120f2100008110200040880000200377ee7dcf3bf770000120f00020140200000a0000020035febdd6f2ff5fc000100080000080100000000030f20000010020000080000020037fefedef3ff7fe000120f220000110020400881100020037eefd5eb3f77ee000120f224330037feffd6f3ff7fef00110f330000010020000000100020037feffdee3ff7fefe0120f3200000180200200c01000200003e7fcef1fb3fe7e0120f2400000101a0200680d0003000000fe5ec3f95f2fe0120f0000000020000080100020000000fdef3ff7eefe0120f1000000000ef3ffff7ee0114f2003febf476e3fb9efea0011f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 36 37 0x41005bbbf77ee780000000100204000800000000000020f3002000008000000000002005efbff7ee7e0000000120f1002004000000000000002005fbbff7ee7f8000000120f31000400808002020000002005bfb7f6ee5fd800000120f230020140000400a0040002005febfd7ea7f5fe8000120f3002000008000020040002001ffbff7ee3fdffbfe0120f4422000ffbff7ee6fdffbfe0110f0000040080000200400020007fbff7ee77dffbfe0120f4200000400840082004200200007bdf7ae775efbde0120f000000a000040002800030000075ffee3ff7d7fe0124f000000800040000a000030000017ffea7ffd5ffe0124f2007abbfdfee2775ffbe0011f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 37 38 0x600c018000000000002001f73fe7ec7f0000000100000000001000000000030f004008010000040000002003fe7fefed7fa000000120f004008010000040000002003ff5fefed7fbc00000120f004008010000040000002003ff7defed7fbfc0000120f24400400c0080000600c0003001ff3fe7ec7f9ff3fe0120f340000080400801402804020003d7fafe57abfd7fa0120f3000000010000040080002000077fefed7f3ff7fe0120f251510000007ff6d7fef3ffc0114f333131310000000f7ad6f7bdef60111f0000000018000304006030000000066d7fcfbf780124f1000000003ed7fffbfbe0114f007f6ddbfec7b6f5f3e0011f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 38 39 0x233000410801000084000002007bef5deeb5f7bc0000120f23200000402800002014020200006bfd7ea7f5febfc0120f00000200000000080000300001dfffeb7fdf7ffe0124f31000005fffeb7ff77ffe0114f5120000007ff6b7fef7ffc0114f210000000006b7fff7ff60114f007effd7feb7f577ef60011f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 39 41 0x108421004000000002005ef7bdee7000000000121f10010000200000000000020067fbfdfe7700000000124f001022044000000000002006bddfbbe7780000000120f2004028050020000000002003ed7fafe57e0000000120f2000000040000100000002007fdfbbfe77eff80000120f34000220440801000200002007ddfabf676efdc0000120f000020040000100200002007fdffafe77effde000120f225000010040040180200002007fcff9f637e7fcff00120f4000020000000100200402007fdffbfe37effdffa0120f200002404801012024000300001bfb7e67e9fdbfa0120f5000003fffe77ffafffe0114f0000000000100010000030000001ffe67ffedffe0124f100000001fe77ffefdfe0114f1000000001e77ffeffde0114f0050ffaef637fbbddde0011f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 41 42 0x22233000000100000400000002007f7faffcf7bff00000120f2000010120000480101002007f6fedf4b7b7f6fe00100008000004000080000030f000421084010842108003007bdef7b8e77bdef780121f002084108010000841002005f7bef7c67bdf7bec0100000000000042000000030f352000080110000440081002000f77eefcd6bbf77ec0120f332200037feffcf7bff7fec0110f20000c018000060080180300003fe7fcf78ff3fe40120f3200000090100200480100200007f6fecf5b7b7f6c0120f10000000000040000800030000001ffcf3ffbd7fc0124f210000000000f7ffbfff80114f0067dfbef076a7fd7f80011f = true := by decide +kernel
  have h35 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 42 43 0x33006effdffaf600000000110f000080300200c00000002007e7fcff8f720000000120f000100200000800000002007eefdffaf77e000000120f233007fdf7ffaf7ff700000114f000100200000801000002007effdfbaf77feff800120f10000080000008001000030001102300400c10820020000e7dcfa9753ee7d80130f00007dffbaf7f6ffdf80300000200400001002000120f00000210802108421080300001def7ad6f5bdef00121f5000001fffaf7ff5fff80114f0000000080210842108030000000f7ad6f7bcef00121f1000000000af7ff7ffe80114f006ee77fbaf7d5defe80011f = true := by decide +kernel
  have h36 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,40),(2,35)] 1 1271599503149543304448 0x44eefcf2e43fbdad000 = true := by decide +kernel
  have h37 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,40),(2,35)] 1271599503149543304448 := Cheap.CC.cast (Cheap.CC.of h36) (by decide)
  have h38 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,40),(2,35)] 1271599503149543304448 0 71 0x1040020000000000002004fbffdf6f400000000124f000084210042000000002006f7bdef6b400000000121f21001000404001000000002006dfdbfb6f6c0000000120f22000a0040200500a0000020075febfd6f2ff400000120f23000020440081102200002007ddfbaf676efdde000120f3000200400000002004002007dffbff2f6ffdffb00120f000200400001002004002007dffbff6e6ffdffb00120f4000000000081000000003000200440000102204002001ddfbbf674efddfb00130f5000300600400003006002000cff9ff2f67fcff900120f20002004000010020000020005ffbff6f67fdffb00120f52000200c0100100200c0020001ff3fe6f4bf9ff300120f5000003fff6f7febfff00114f0000000100421084210030000001ef6b5ef79de00121f11100000003f6b7fef7bf00114f00000000d6f7bdef6b00300000000200042108400121f0000000000100102000030000000016e7fefdfd00124f = true := by decide +kernel
  have h39 : Free.Cover 36 ([(23,43),(3,40),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h38)) h37
  have h40 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,40),(2,35)]) (mask := 0) (j := 43) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h39
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 44 45 0x222224000410820002080000002007bed7deeb5f7800000120f23000400800000004008002007bff7fcef5ffbff400120f34000004800010024048002001bfb7f6ee5fdbfb600120f20004008000020000080020003ff7feef57fbff600120f320001ff7feef5dfbff600100000000000200400000020f00006b5ac6b5a56b5a003000014a528425294a400121f1000000ffeef7fdeffe00114f21000000000ef7fdfffc00114f003af4ffcef557ebfc00011f = true := by decide +kernel
  have h42 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 45 46 0x31003effbfdef000000000114f31006efffddef600000000114f3100008110000440000000200767eefdcf3a0000000120f30040090100240400000020037d6feded3f8000000120f2223333351345003def7bdaf7bdef7800111f2000c0180100600c0100020073fe7fced1ff3fe400120f0008010000040080100020017feffdef1ff7fec00120f2334552200000f7bdef7bdef7800311f5155550000007bdef7bde77800311f002edb77dad4fdf7fc00011f = true := by decide +kernel
  have h43 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 46 47 0x222001002000000010020002006ffdff3ef7feffd000120f001002000000010020002006ffdff9ef7feffd800120f3001000000000010020002006ffdffaef7feffd800120f2000002000000010020002000ffdffbef6feffd800120f0000120200400901200020001edfdbeb7d6fed800120f000000008000180000003000003ff3ef7e7bff800124f2007dd7ff0ef4dfaff800011f = true := by decide +kernel
  have h44 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 47 49 0x23004008000020000000002003fd7fefed7f8000000120f254004008000020000000002003ff7feeed7fbff6000120f24004088100220400800002003f77eefc57bbf76000120f50000080000200000800020007f7fefed77bff6000120f000001febef7febfc000300000200400001002000220f000000000020040080002000000fefed7fbef6000120f0000003ebef7fefbc000300000000400001002000220f00000000001020020000300000000fee7dffdc000124f007ddefeee777fabc000011f10020140000500000000020057ebfd7ea700000000120f333005bfbff7ee780000000110f2223002000000010020040002005ffbfe7ee7fdffa000120f230002044008010220400020005fbbf76e67ddfb000120f000004000010020040002000003ff7ee7fd7fb000120f0000000100300600c0002000001fe7ec7f9df3000120f0000003f3ef7fefbd000300000000400001002000220f000000073ef7feff5000300000000400001002000220f0071e7fe7ef37f5b7000011f = true := by decide +kernel
  have h45 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 49 50 0x23004018010020000000002003de7fcfe97c0000000120f223000010000000080100002007feffdfe97f7fec000120f32000010100240480100002007f6fedfca7b7f6c000120f30000100000000801000020007effdfeb777fec000120f50001fffdfef79fffc000114f00007dfdbef7f6ffc000300000200400001000000120f3000000080002200800003000007f5fef5df73c000220f1000000040080180300002000003f9fe37e7bcc000120f0000001dbef7fefdc000300000000400001000000220f0000000000400800000020000000dfeb7f7fec000120f003db7fdfec7573cc000011f = true := by decide +kernel
  have h46 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 50 51 0x22230000a0100280400a00002007f5febec77aff58000120f30008210020040082000020077defbde73ef7d8000120f2300002000008000020000200001ffbfe77ebfd8000120f00000040088110220000200001fbbf676eddd8000120f2000000080400200400003000001f3baf7dfdb8000200000000400000000000030f003f3ffbee57f8df8000011f = true := by decide +kernel
  have h47 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,40),(2,35)] 1 64871904053886976 0xe678a72d0900000 = true := by decide +kernel
  have h48 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,40),(2,35)] 64871904053886976 := Cheap.CC.cast (Cheap.CC.of h47) (by decide)
  have h49 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,51),(3,40),(2,35)] 64871904053886976 0 71 0x23005fbff7fef400000000110f3006fbff7fef600000000110f222313000010000040000000002007eaff5feb7c0000000120f2222233003ffbf7fef6ff800000114f234007fbef7fef7dfe00000110f3350008010020040080000020077bee7def3df7a0000120f345007fbff6fef7dffb0000110f345007fbff77ef7dffb0000110f000100200000801000001007effd7faf77fef0000020f30077bef7dcf3df7b0000100080100200420840000020f320000440008002000000030077bbf5b0b7dffb0000200000002460000000000130f342000100200400801000002007ebfd7fae75feb0000120f3340004008010020040000020003bf77eef55fbb0000120f3420003bff7fef79ffb0000110f30000000000012005000030000bff7fef6cffa0000220f00001fb77ef5f9f70000200000040800204080000122f000000000000200400003000007f7fef7df7b0000120f000001f7bef7febf0000300000200400001000000120f5000000000400200400003000001f7baf7dfdb0000220f000000000000200400003000000f7fef7dfeb0000120f00000037bef7fefb0000300000000400001000000220f00000000000120050000300000017fef6dff80000220f = true := by decide +kernel
  have h50 : Free.Cover 36 ([(23,51),(3,40),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h49)) h48
  have h51 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,40),(2,35)]) (mask := 0) (j := 51) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h50
  have h52 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 52 54 0x221000120040080901000002007edfdafa776fec0000120f000100000400801000002007effdffad77fec0000120f240009000024040090000020076fedfdae37f6c0000120f000102004400811000002000efddfbaf67eec0000120f000300400c018030000020000ff9ff2f63fcc0000120f350000001ffef7ff780000213f007b7fdefec6b7f80000011f2222000080000200400800002007f7fef7cf7bff60000120f000200400001002000002007dffaff6f6ffde0000020f3500469ca34a51a728000010019634cb0a658d20000023f000c404188023100000020073bfae7675cefe0000124f0000080020408102000020001f7efdeb75efc0000122f00000008000022040000300003fe7fef7d9fa0000220f003dafef7277dbfe0000011f = true := by decide +kernel
  have h53 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 54 56 0x20000010000300000000020077fe7ffec700000000124f231002004001012024000002005bfa7f6ee5fda00000120f23000000001002004000002007bff7fecf5ffb00000120f0006004018030060000020001ff3fe6f47f900000120f20067be7ff8f75ff00000011f2234000204008811020000002005dfb3f76e6fdd00000120f34001202004001002000002006dfd9fb6f6fed80000120f002004000010020000001005ffbbf7ee7fdf80000020f000100200000801000001007eff9ffaf77fe80000020f23000200000001002000002003dffbff6f2ffd80000120f20076ff1f78f3eff80000011f = true := by decide +kernel
  have h54 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 56 57 0x2300088010220040000000200767eefdcf3a0000000120f20008000020040000000020077f6ffdef3ff000000120f30008200420801080000020077deebde73ef600000120f40077fefbdef3ff600000100080000000400800000020f007ffeffbe77ffa00000100000000008000400000023f000200400001002000002007dfebff6f6ffc00000020f3000a0040280100a0000020075febfd6d2ff400000120f0008080120240480000020017f6feded1fb600000120f30000000020000080000020007feffdef37f600000120f0000400800022000000030003bef7fef59fe00000220f3005ed6ebb6d537e00000011f = true := by decide +kernel
  have h55 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 57 59 0x2300080100a0140200000020057f2ff5ee3fd000000120f000010000040080000002007febfdfeb7f7800000020f345005ffbff7ee7fd800000010f0008010000040080000020077faffdef3ff000000020f2002000108210420000002005f7bef74e7bd800000120f23003ff3fd56f6f7800000011f220010010020040180000020067fcf79ef3fe400000100080000400000000000030f4007ffdfefef7ff400000213f4007ffdffbef7ff400000213f000400800002004000002007bfd7feef5ff800000020f4007ffdfffaf7ff400000213f1000400804002014000002000bfd7faef4fe800000120f200006008800120000000300039df77ef69fc00000220f340000000040000100000020001bdf7bef7dec00000120f001ffdf6aaf61fc00000011f = true := by decide +kernel
  have h56 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 59 61 0x1007deffffcf7c0000000114f000000020040080000002007fefedfeb7f6000000120f2007fedff7ef7fe000000213f1003feffffcf3fe000000114f007defef7ef3fe000000011f22221004100210020840000002003ed7defad778000000120f004100210420840000002003ef3defad77b000000120f004000010020040000002003ff77efed7fb000000120f007ff7effaf7fd000000100000000040002000000023f5007ff5ffbef7ff000000213f004000010020040000002003ff7fefec7fb000000120f5000180210620c40000002001e77cef8d53b000000120f0000000100200400000020007f7fefed77b000000120f0000004108210400000020001f7bef6d6db000000120f0013d36fbee55f000000011f = true := by decide +kernel
  have h57 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 61 63 0x2330008010020040000000020077b6f7def3d8000000120f22007fbdfefef7f8000000213f2006fb7fcfee7f8000000011f5000000040080000000002007fddfbfe77ec000000120f5007fdfebfe77ec000000100000004008000000000020f4007fddfefef7fc000000213f2007fddffbef7fc000000213f000401084210840000002000bdef7bce678000000121f0000000400801000000020003dffbfe77ac000000120f500000004028050000000200005febfc77a4000000120f007fddeebef6b4000000011f = true := by decide +kernel
  have h58 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 63 65 0x4000000200400000000002007ebfdffaf760000000120f007efef7ded7e0000000100000100202000000000024f2001000080004000000002002aa8155402a00000001004457e22af100000000033f4000040280000a00000003007ebfd7fa7740000000120f20000400800020000000030000bff7fef5c0000000220f007ebff77e37c0000000011f11007777ffeef700000000114f000410024801200000002000b6845b462d0000000100700738029400000000033f1007f7dfbfef7f0000000213f14007f7feffcf7b0000000110f1007f7fffeed7f0000000114f000000100200400000002001f7feffcf5b0000000120f00777f7bfcd5f0000000011f = true := by decide +kernel
  have h59 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 65 67 0x801000000000002005bff7feef400000000120f2007bf9fdfcf680000000100000202000100000000023f2007bfddffef780000000213f007bfffcfef680000000100000002000100000000023f2007bfdffeef780000000213f000080901200000000002001b7f6fecf580000000120f005bfbdeeef580000000011f000000400801000000002007dbfbff6f6c0000000120f21114003def7bdef780000000111f2007dfdeffef7c0000000213f2007dfdfdfef7c0000000213f2007dfdffeef7c0000000213f00092b4490a24000000010074d4bb6a5580000000023f001ce739ce7380000000200210842100400000000100401084200040000000031f0000014028050000000020001febfd6f280000000120f007dafedea7780000000011f = true := by decide +kernel
  have h60 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,40),(2,35)] 0 0 68 0x73bff7fef700000000200004008000000000000020f410071ffdffef700000000211f0076bff7fef700000000200004008000000000000020f00724fd67eb300000000200053029804400000000021f007003c21e100000000020007bc3de0e700000000021f10077dffefef700000000011f111220037fdffeef700000000011f10073ff5ffef700000000200040020000000000000021f120073ffdffef700000000011f11140063f3579af4000000002001404a0240100000000021f1111141120073fbdfdef600000000011f200777fffeef700000000014f11110000440804000000000030077bbf7ba7700000000220f410073ffdffeb700000000211f0040080100000000000020037f7fefed700000000020f0002cc1660a3000000002007533e99e4400000000021f140037feffdef300000000010f440017bff7fef500000000210f0007bff7fef600000000200004008000000000000020f = true := by decide +kernel
  have h61 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,40),(2,35)] 0 68 71 0x37bff7feb000000000200004008004000000000020f111110067ff3ff8f600000000011f = true := by decide +kernel
  have h62 : Free.Cover 36 ([(23,67),(3,40),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h60)).app ((Cheap.HC.of h61))) (Cheap.CC.zero (N := 36) (st := [(23,67),(3,40),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h63 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,40),(2,35)]) (mask := 0) (j := 67) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h62
  have h64 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 68 70 0x110057fffafef400000000114f111005e33ef98f400000000100008c00460000000000023f2005ffcfffef400000000213f1005fff6ffef400000000113f2005ffdeffef400000000213f1005ffffb7ef400000000114f25110017fffafef000000000114f0056fe6f76f000000000011f1002ffffdfef000000000114f110067fffcfef600000000114f1006fddfffef600000000213f006ffdf7fef200000000100000008000400000000023f22002ffff5fcf60000000010040000a000000000000024f0027dd7ff8f600000000011f = true := by decide +kernel
  have h65 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,40),(2,35)] 0 70 71 0x311111111110035ad6b5ad000000000111f2111003def7bdef000000000111f2003fffddfee000000000100000020001000000000023f0030a8d84460000000001000f5727aa9000000000023f003def7bdcf000000000100021084200000000000021f1003ffff7fed000000000114f0037edfdecd000000000011f = true := by decide +kernel
  have h66 : Free.Cover 36 ([(3,40),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app (((Cheap.HC.of h9)).app ((h15).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app (((Cheap.HC.of h19)).app (((Cheap.HC.of h20)).app (((Cheap.HC.of h21)).app (((Cheap.HC.of h22)).app (((Cheap.HC.of h23)).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app (((Cheap.HC.of h34)).app (((Cheap.HC.of h35)).app ((h40).app (((Cheap.HC.of h41)).app (((Cheap.HC.of h42)).app (((Cheap.HC.of h43)).app (((Cheap.HC.of h44)).app (((Cheap.HC.of h45)).app (((Cheap.HC.of h46)).app ((h51).app (((Cheap.HC.of h52)).app (((Cheap.HC.of h53)).app (((Cheap.HC.of h54)).app (((Cheap.HC.of h55)).app (((Cheap.HC.of h56)).app (((Cheap.HC.of h57)).app (((Cheap.HC.of h58)).app (((Cheap.HC.of h59)).app ((h63).app (((Cheap.HC.of h64)).app ((Cheap.HC.of h65)))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,40),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h66
  exact h66

theorem seed40 : checkOwnerSeed 36 40 = true :=
  Free.cover_seed r36 (by decide) top40

set_option maxHeartbeats 0 in
abbrev top41 : Free.Cover 36 (Cert.seedSt 36 41) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 0 9 0x40080800003000000000d37f7f7fec0124f1000000000db7f7fffec0114f11000000000000010200803000000000df3befdde40023f0000000009f7bdfffec0100000000040002000000023f510000000000408000400010000000009b77ddfbec0023f000000000d33bfdffec0011f10000000005f3feffff40113f20000000005f76bfffd40100000000000014000200024f210000000005f7fbf7ff40114f10000000005f7fbfffd40114f0000000005f17fe7fd40011f1111110000000001e57bdef780111f210000000000f6ff7fff80113f0000000000f7fb7fff80100000000010000800000023f210000000001f7fdffdf80114f1110000000001f6fdffdd80114f0000000001f4fbf7dd80011f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 9 11 0x2200040003000000003dd5dfffbbc0124f000000000000a00010003000000003de75fffebc0124f0000000001f101f8a0c01000000003c06be075b00023f2000000002df7f7fbfbc0100000000100008000000023f111000000003df3dffe7bc0114f1000000003df7dfffdbc0114f10000000005f7dffffb40114f000000003dc7bf7adb40011f0000000015f7dbfffdc0100000000080004000000023f22110000000014a51a528d001000000000912658d30c0023f000000001df7ebfdfd40100000000000014000080024f1000000001df7efffedc0114f000000001df7df9dedc0011f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 11 12 0x20004400000030000000055f7bbfff700124f0000000058f7bdef7380300000000210042108400221f1000000007cf7bffff7c0114f1000000007dd7bffff7c0114f5111130000000004210842108030000000021004210840020000000018c6318c6300131f110000000005c602e7414010000000078117d08b680023f22000000000082004100003000000007575fbbef5c0023f112000000001000080004003000000006dd7f6eff340023f000000005df7efdff7c0100000000200010000000023f11000000007df7bfb7f7c0114f11000000007de7bffdf7c0114f0000000070c77ad5f7c0011f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 12 14 0xbdf7feffc000300000000400001000000220f2511300000001edd6fdffdf80114f100000001fdf6f7ffdfc0114f2200000000004400220000300000001f5b3fbddddc0023f00000001080684074280100000000f5f17af89d40023f0000000069c134a09a401000000019436cb1f4580023f100000001fdf6ffff5fc0114f11100000000fd76ffefcfc0114f1000000007df6ffffd7c0114f200000000fd57f2bf4780011f0000000084210842000030000000059d6f7bdec00121f100000000200004000080300000000ddb77bffef40124f00000000bdf6dfffefc0100000000400020000000023f251100000000257012b809c0100000000c887e447e200023f2100000000fdb77ff7efc0114f11100000000f5f77effcfc0114f200000000ddb6fcf7cf80011f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 14 15 0x2bdf7feff8000300000000400001002000220f1000000015c942bd280003000000022161d42d3000224f00000002108421080000300000001cd73def7bc00121f11000000020002c0001800300000001fcb53ff7a7c0124f00000002fdb37edfbf40100000001004081200080023f00000002fc757f3fbf80100000001018080c00040023f00000002fdf67fffbfc0100000001000080000000023f100000001fdb537f7a7c01000000020040c0081800024f2200000000614431a618c010000000394b3ca59a500023f00000002fdf77dffbfc0100000001000080000000023f5100000002fdf77effbfc0113f00000002fdf77fefbfc0100000001000080000000023f1000000007df5ffffb7c0114f000000001084210800003000000000d73def7bdc0121f2000000025cf0f0efb4c0011f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 15 17 0x400008000100030000000bf9f77ffeef80124f0000000bfdf1fffeffc0100000004000200000000023f00000007bde67bdef780100000008401084200840021f0000000bfdf5dffeffc0100000004000200000000023f0000000039b01d5c0ec010000000fc447e222f100023f510000000bfdf5ffdeffc0113f0000000ff9f2df5effc0011f55311300000003dcf7bdef7bc0111f100000007fdb3ffff7fc0114f2000000005ce02e741700100000007a113d18968c0023f52111200000005bdd6dfef6fc0013f200000000008400100000300000007fd73ffed7fc0124f100000003fdf3ffff3fc0114f00000007fcb3cffd3fc0011f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 17 18 0x1000004048000030000000bfdf7bfb58000220f10000001fede7fffdfe00114f0000000021300424000030000001fd4c7fbd9ff00124f10000001ffdc7fffdffc0114f20000001ffda7f7f5ffc0100000000005000080000024f000000158082c045608010000000a7d753eb89f40023f10000001ffde7fff9ffc0114f0000001be5d7b6f9ffc0011f = true := by decide +kernel
  have h8 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 18 19 0x5111330000002fe5f7f3fbf800113f5130000003fbdd7f7fbfec0114f0000001084210842108030000000e7184e739ce40100000021084210802100031f50000002ffdf77ffbffc0113f5220000000040002000100030000002f3df79ffbcfc0023f0000002bfdd5fdeaffc0100000014002200110000023f100000007fdd7fffb7fc0114f3100000000fdd77ffbefc0114f220000003fedc73dfb6cc0011f = true := by decide +kernel
  have h9 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,41),(2,35)] 1 10649048580251648 0x25d540d5d260000 = true := by decide +kernel
  have h10 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,41),(2,35)] 10649048580251648 := Cheap.CC.cast (Cheap.CC.of h9) (by decide)
  have h11 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,41),(2,35)] 10649048580251648 0 45 0x50000007ff5b7fff7ff00114f50000007ffd37fff7ffc0114f0000000040400800010030000007fbd97f7f7fec0124f252111100000000cc006600330010000005721e391f5c8c0023f5500000028301018020c00300000005cc82e7417380100000042016100b08040033f0000002480104001200030000000008000400020020000005a316518b68c401000000014480a3405180043f5130000000399c0cce0e64030000007c443623171180023f0000004210840100420030000003ded73def7bdc0121f0000001020044080110030000006fddf3b777eec0120f30000007ff9b7fd77ffc0100000000040000800000024f0000000018400300004030000007fe5b7fcd7ff80124f550000003ffdb7fff2ffc0114f0000000000500002000030000000ffda7fff4ffc0124f5513000000077db7eff77dc0114f3300000000fdf7bff7eec0110f233000000003df7bff7fac0110f2222 = true := by decide +kernel
  have h12 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,19),(3,41),(2,35)] 10649048580251648 45 71 0x1000004000000030000002ffdf7bff00000120f300000077bdf7fef70000300000000400001000000220f30000001001414000000030000006dfcb6bff78000220f515000000479de3def1ec00300000028401420021000223f = true := by decide +kernel
  have h13 : Free.Cover 36 ([(23,19),(3,41),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h11)).app ((Cheap.HC.of h12))) h10
  have h14 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,41),(2,35)]) (mask := 0) (j := 19) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h13
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 20 22 0x108800400800003000001e775f7bfd70000220f25000001fff4f7ffdfff00114f22000000008000410020801000001f77df3bedddf40023f000000048400420121003000001fb79f5bddedec0023f0000001ccc06260733001000001e331f199d8ccc0023f2000001f775f1bfdffec0011f000000bfbdf7fee80000300000000400001000000220f1000000108800000800003000000e775f7bfe70000220f5000000600c008020000020000009df1f67fcfc000120f1000000ffbd77ffeff800114f0000008421004200840020000007bd4f7bdef7b00121f000000fffd77ffefffc0114f252000000bef5d77befbdc0100000041002080004000023f2000000b5b575fbefff40011f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 22 24 0x1002004000000002000006efddf3ff7e0000120f1000004100000400900003000003edfd77bf76c000220f4000000002004000010003000006ff9df3ff7fe800120f11000001000420020400003000006ffc9d7f97bfe00124f5000007fff977ff7fffc0114f000004489122440912003000003b76cc5bb76edc0122f0000008010000040080010000077fedf5ff3ff7c0020f222000007edad65ff7afbc0011f000000ffbdf7fea00000300000200400001000000220f000000100000400800003000003cffdf7bfb40000220f50000008210020801000020000037cedb5f7bee000120f000003ffedf7ffbffe00114f000003fffdd7ffbfffc0114f4530000037fedf5ffbff7c0010f000002fffd777fbfffc0100000100008000000000023f433311330000000f79d6f7bdef40111f2000002deedd57fbdfdc0011f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 24 25 0x44000007effdf7be000000210f00000200400000000000200000dfbbdf7feff8000120f00000dfebdf7feffc000300000200400000002000220f200000bffbdf7fefff800213f41300000011080220004400300000fcef5d1deff3bc0124f300000dffbdf7dcffdf40300000200400002002000020f3300000007bdf7feff5fc0110f3400000000004008000000300000001bdb7f6fedfc0120f30000000075f7fefff7c0114f0000000004008010200020000000019f77eefddc0120f000007fabdd7deff55c0011f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 25 26 0x3300000410008040890000300001be7fd77bd760000220f44444455115445333300000e7394e739ce7300311f00000004100080001040300001ffbedb77dffef80124f000008048400400121003000017fb79f5bdfedec0023f4520000148048402520128030000037fb1b798dfec40123f23000000008000400841003000000007de7bdf7aec0120f234000000000de7fdffbec0110f000007f7f5b5bdffacc0011f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 26 27 0x3000008010020000080002000037fefd57fbff7fc0120f4443000037fefd97fbff7fc0110f000008010020000080003000037fefdd7f3ff7fc0120f53000003ffddf7fbbfff40114f222200003feffd37f3af5dc0011f = true := by decide +kernel
  have h20 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,41),(2,35)] 1 8958183324696838144 0x7c51dc45756200000 = true := by decide +kernel
  have h21 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,41),(2,35)] 8958183324696838144 := Cheap.CC.cast (Cheap.CC.of h20) (by decide)
  have h22 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,27),(3,41),(2,35)] 8958183324696838144 0 71 0x4400001002004000000000200006dedfdb7b7c00000120f00007cffbdf7f6e00000300000200400001000000220f00001002004000000000200006f7dfdb7f7f00000120f00000010000040080000300007fcffdf7b7f40000220f000008108800400800003000077e775f7b7f70000220f00001002004000010000200006ff9fdb7f7fe8000120f00000010014140084000300007fedfcb6b7f78000220f00004210842100421000300003def59d6f7bdec00121f40000104608c110230440300004fb9f436e7dcfb80120f44400000000084100210400300006fbdf536f7defbc0120f300001002004000000000300006ffdfd97f7feffc0120f400007dffbde7f6fedf80300000000400001012040020f000000ce80654033a000300005a316d10b68c5b40100002500108001400480033f443300006ffdfdb777feffc0110f00001002004000010000300000ffdfdb7f5feffc0120f3000000020040000000003000007fdfdb7f77effc0120f224330000003dfdb7f7faffc0110f2222311300000000bde7f7fdeec0114f222222 = true := by decide +kernel
  have h23 : Free.Cover 36 ([(23,27),(3,41),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h22)) h21
  have h24 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,41),(2,35)]) (mask := 0) (j := 27) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h23
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 28 29 0x300008010000042080000300007faffdf7adf00000220f0000200400800002000030000dff9fd77effdc000120f40000000400800002000030000dffbf977effdff80120f40000200000800002004030000dffbfd37effdff80120f330000220440000102004020000ddfbbd57eefddf80120f44000040080180200600c0200009ff3fc73cff9ff00120f0000200400800002004030000dffbfd776ffdff80120f222220000f7bdf9936fde79c0011f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 29 30 0x17feffdf790000000200000010000040000000120f0000400801000000000020001bdf7fcf7dfc00000120f20000400801000000000020001bfb7fcf7dff80000120f50001402805000014020020000bfd7e8f75febfc00120f0000400801000004008020001bff7f8f7dffbff00120f0000400801000004008020001bff7fcf5dffbff40120f0000400801000004008020001bff7fcf75ffbff40120f300004008010000040000300003ff7fcf7d7fbff40120f2200017d3fe9f557feefc0011f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 30 31 0x3100027feffdf7a0000000210f3331000001002004000000002000376efddf3bf000000120f2300003000000000000000300034eeffdf7bfe00000220f44300037fedfdf7bff7c000110f224300002000008010080100300035febf577aff5fe00120f223130000001dfde7bffdf7c0114f23300000000fdf7bff7eec0110f000296fdf5f7bd7dafc0011f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 31 32 0x1002004000000000020006f7dff9f77f000000120f2110005002000020050000020002ff5fe9f57fa00000120f4430006bfd7e8f75febfc00100014000050020140000020f30006ffdff9e77feffdc0100010020040000100000020f44000200200c010030060030004ff9ff1f47fcff9c0120f000300600c010030060030000ff9ff1f63fcff9c0120f00000020040000100200300007fdff9f777effdc0120f22220007f57fede537abefc0011f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 32 33 0x2004008000000000020005ffbff5f600000000120f2000300600c00802000002000cfe9ff1f67fc00000120f44000000440880102200002000ddfbbb576efddf800120f4000200440880102204003000ddfbbd576efddf800120f000200400800002004002000dffbff5d6ffdffbc0120f432000008410820040004002000df7bef5d2fbdf7bc0120f330002014028040020040020005febfd5f27f5febc0120f433000001bff5f6ffdffbc0110f2220007faff9dd27fd7df80011f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 33 34 0x4008010000000000020013ff7fedf500000000120f000400801000000000002001aff7fedf5e0000000120f000400801000000000002001b7f7fedf5f0000000120f000400801000000000002001bf77fedf5ff000000120f4000420041080100000002001bdf7bed75efb00000120f3000440881100200408002001bbf77acf5dfbbf000120f330004008010000000000020003ff7fedf57fbff7c0120f0000108210400841080030003ef7dedb5b7bef7c0120f243330000007fedf5ffaff7c0110f30000000ffdf5fffebfc0114f300000000fdf5ffffafc0114f210000000005f5ffffbf40114f0016777fbdf53faeed40011f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 34 36 0x280500a0100200000020017eaff5de3fc000000120f0009012024008000000020036f6dfd9f37f000000120f0008010020000080000020037fcffddf3ff400000120f0008010020000080000020037fefeddf3ff7fe000120f2430000410820002084100020037bef7dcf3df7bef40120f40000010020000080100020017feffddf1ff7fefc0120f233000001022040080100003000002fdddb3f73eefc0120f200000000210020841080300000003dcf3df7baf40120f2003fe5fe7cf1f79fbec0011f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 36 37 0x2104208400800000002005ebbdf79e778000000120f00300600c000030000002004ff1ff3de7fc000000120f4002024048080100200002005fdbeb7d67edfc0000120f3003006008000010000002004ff9fd3de7fcff8000100000000400000004000030f430020140200400a0100003005febfd7d27f5febfc0120f42200000600c000010020002000ff9ff3de5fcff9fc0120f44320003fbff7de7bdffbfc0110f22431113300000007bde77bdef780111f1000000003de7fffdfbc0114f5110000000019e7ff7dfdc0114f007fb7edfd65af7ef9c0011f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 37 38 0x1006ffefffdd600000000114f0042084108010000000020035f7bef5d600000000120f0040580b0140200000002003f27f4fc97d0000000120f004008010000040000002003fe7fefdd7fa000000120f004008010000040000002003ff6fefdd7fbe00000120f3004208410801002080002003df7baf5d6fbdf0000120f000008010000040080002000ff7fefdd6fbff7fc0120f0000080100000400800030001f7fefdd7dbff7fc0120f000005060080c0141800300000af9fd573eebe7c0124f0000000084010842108030000000379d6f7bdaf40121f5110000000075d7fefbf7c0114f10000000001d7fffbff80114f00676efbfdd6deffb780011f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 38 39 0x10020000000000002007eeffdfdb7e0000000120f1000030060000180000002007f8ff9fd37e0000000120f000110220400881000002007eefcdf9b777ee0000120f3000410821002084000002007bef75edb5f7be0000120f3000010000000080100002007feffdbdb7f7fef800120f35001012024000090000002006fedfdbcb7f6fedfc0120f001012024000010000002006fedfdbd97f6fedfc0100000000000008012000030f4422003feffdfdb3f7feffc0110f33200006ffdfdb7f7feffc0110f3511200001dffbdb7f5f7fec0114f51100000001fd37ffe7dfc0114f211000000003db7fff6fbc0114f007ebfe7bc93f5ffcbc0011f = true := by decide +kernel
  have h35 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,41),(2,35)] 1 2305836179415235501888 0x7cffe7bc55a0ff1f400 = true := by decide +kernel
  have h36 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,41),(2,35)] 2305836179415235501888 := Cheap.CC.cast (Cheap.CC.of h35) (by decide)
  have h37 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,39),(3,41),(2,35)] 2305836179415235501888 0 71 0x23000020240400000000002007edfdbf97760000000120f22002020048010120200002005fdbf37d67edfd0000120f2000000040000100200002007fdffbbd77effdf800120f000020040000100200402007fdffbfc77effdff80120f000020040000100200402007fdffbfd57effdff80120f44000004008010120240402001fdbfb7d65edfdbf80120f440000000000001002004020003dffbfd77affdff80120f30000202404008010024030000dfdbf9776fedfd80120f200002204400011020040200005dfbbd77e6fddf80120f00002004000010020040300001ffbfd77ebfdff80120f3100001bfffd77fdefffc0114f3500000bfffd77feefffc0114f00000000400008100100300000007bd77f7ef7ec0124f00000002100421080200200000001ed73def7bdc0121f2151000000000567ffedff40114f = true := by decide +kernel
  have h38 : Free.Cover 36 ([(23,39),(3,41),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h37)) h36
  have h39 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,41),(2,35)]) (mask := 0) (j := 39) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h38
  have h40 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 40 42 0x222000040480801200000002007db7b7f4f6df000000120f2222000040080000200400802007fbff7fcd7dffbff40120f44000040080080300600c02001f9ff3fc75cff9ff00120f2000000000000008000403000000fffcf7ff6fff80123f51135300000000c4318c6318c030000000318c6318c2300121f100000001fcf7ffdfdfc0114f005bf7db3cd5f7ef9fc0011f = true := by decide +kernel
  have h41 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 42 43 0x300600800000000002006cff9ff1f600000000120f2002104208010820000002005ef3df79e77d000000120f22000100280100a01000002007ebf57f8f75fe00000120f42000102204000810022002002efddfb9f37eefdd80120f350001dffff9f7df7fff80114f312000007fff9f7fcfffe80113f0000000bd8f7bdee7b80300000004210042108400221f30000000001000020000030000000038f7ff5ffb80124f10000000009f7ff7ffe80114f006df37ff9f3defefa80011f = true := by decide +kernel
  have h42 : Cheap.hClass 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,41),(2,35)] 1 1435735687994902700800 0x4dd4d5d160af3de3000 = true := by decide +kernel
  have h43 : Cheap.CC 36 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,41),(2,35)] 1435735687994902700800 := Cheap.CC.cast (Cheap.CC.of h42) (by decide)
  have h44 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,41),(2,35)] 1435735687994902700800 0 49 0x3300000140000500a0140020075febfd5f2ff5fe800120f001084210042108421003006f7bdef1b5ef7bde00121f33000a0040200400a0140020075febfd572ff5feb00120f3455007faffff5e7febfff00114f322002204408010002004002001dfbbf75e2fddfbb00120f3000200400000002004002001dffbff5f4ffdffb00120f3000000400000002004002000dffbff5f6ffdffb00120f3444444111222220000b4c650632d319600300004b00258012c00900023f0000ef7bd4f7adef7b00300001084210042108400221f000000008000110002003000007ff75f7ee7ffd00124f5000003fff5f7febfff00114f411000000079410f3c01e0030000001061e60c3dc100124f00000000004210842100300000000f5b5ef7bce00121f10000000075f7fefff700114f0000000000000900010030000000035f7f6fffa00124f = true := by decide +kernel
  have h45 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 1 [(23,43),(3,41),(2,35)] 1435735687994902700800 49 71 0x233006dffbff5f600000000110f22221000200420041082000002007deebdf5b6f7c00000120f222 = true := by decide +kernel
  have h46 : Free.Cover 36 ([(23,43),(3,41),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h44)).app ((Cheap.HC.of h45))) h43
  have h47 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,41),(2,35)]) (mask := 0) (j := 43) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h46
  have h48 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 44 45 0x3003f7fffedf000000000114f222231000400000002014000002006bfd7fadf5fe800000120f2005ef7bded63def7bc00100210842008421084200021f335200077ffbedf77dffee00114f00003a212d109a884e003000005de80e74177a000100000000400020001000033f000004ce0067093384003000000008000400020002000003316d90b64c5a00133f5000003ffedf7fdbffe00114f00000000c0801a10020030000000000400008000020000003f2d37e5e3fc00134f00000002008421080200200000001ed73def7bc00121f0035eddfede77b3bbe00011f = true := by decide +kernel
  have h49 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 45 46 0x2310020010000140280000020057faff5de3fd000000120f330000090100240480900020037f6fe9dd3fb7f6800120f0077feffdcf3ff7fec00100080100000400801000020f3220008400800042080100020077bef7dce3df7bec00120f333420000010400c41881100020007cef9dd32e77cec00120f00020140080500a0140030001febfd5f2bf5fe800120f241151500000003dcf7bdef7800311f00000000040004800000300000003d9f7fb7fbc00124f000000000100421080002000000001cf7bdef7800121f0077fbff9ce6bff73800011f = true := by decide +kernel
  have h50 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 46 47 0x22001402801002010000002006bf57fadf5fe000000120f233001002008010030060002004ff9fe3de7fcff8000120f001002000000010020002006ffdffb9f7feffd800120f33452001102240480911220002000e5dcbb9752ee5d800120f0000210800108421080030000def7bde76bdef000121f5000007ffbdf7f77ff800114f000000040000880010003000000fbbdf777efe800124f50000000fbdf7fefef800213f100000007bdf7f7ff7800114f500000000bdf7fffbe800313f003ef7beb9f5ef6e6800011f = true := by decide +kernel
  have h51 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 47 49 0x222004000000020040000002003ff7fefdd7fb000000120f400500a000020050020002002ff5febdd7faff4000120f00200c0080300600c0002001ff3fe7dc3f9ff2000120f0000080000200400800020007f7fefdd77bff6000120f00003dfebdf7faffc000300000200400001002000220f2007f17febdf37bbfe000011f22002004000010020040002005ffbff5de7fdffb000120f225002044080000200000002005fbbf77ce7ddfbb000100000000010000000000030f30020040200500a0140002001febfd7da3f5feb000120f000006004010030060002000ff9ff3de6fcff9000120f000004000000010000003000003ff7df7fe7ff000223f1000001ff7df7efdff000114f005fefff5de2ff5ff000011f = true := by decide +kernel
  have h52 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 49 50 0x23000030040080180000002007f8ff9fd37e0000000120f2222000010000040080000002007fefddfdb7f7fc0000120f000010000040080100002007feffdedb7f7fec000120f40000300400c0180100002007fcff9fc37e7fcc000120f332000050080000280100002007f2fe5fca797f2c000100000010010040040000030f000010000040080100002000feffdfdb6f7fec000120f3000000100041400840003000007edfcb6bf778000220f00000001bdf7feff8000300000000400001000000220f0077a1ddece6ff7f8000011f = true := by decide +kernel
  have h53 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 50 51 0x2000020000080100000002007f9ffbfd77e8000000120f2345007f5fcbfd77aff40000100002010008040000000020f4000020000080100000002007fdff3fd77effd0000120f5007f5febed77aff5800010000a0000080500a0000020f23000040080180300600002003f9ff3fc73cff98000120f00002000008010020000200001ffbfd77ebfd8000120f00000020048090120000200001fdbf9776ded8000120f00000000008010020000200000ffbfd77eefd8000120f0000000010821042000030000003bed75efb98000120f007f3dd3edd3f8fb8000011f = true := by decide +kernel
  have h54 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 51 52 0x100000040000000002005efff7fdb400000000120f20073ffb7fdf780000000200080040000000000000120f231007e7ff7fdb7f0000000110f000100000040080000002007edff7fdb7f4000000120f0001000000c0020000003007efbf7fd37fd800000120f334007effb7fdb7fdf80000110f4141003cee625c773d2e0000300431085218042900000221f0057e6b535f1afcd0000200281940c80650320000120f151224001523700811bc0500003006adc03b56601da0000221f44000401004000842100003007bdef7bdc77bde0000221f000421004000842100003007bdef7bde77bde0000121f33510001ef73dcf7bdef0000300001084200002100000221f33300000040000010000000300001fb7fdf7edff0000220f44400000100001080010000300000ef7bde77ade0000221f44000001e7fdf7ffdb0000300000010000000040000223f00000073dcf7bde70000300000004210042100000221f100000000409084210000300000037bd673bda0000221f3400515ba5fd4510100000110f = true := by decide +kernel
  have h55 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 52 54 0x23007bffdffdf380000000114f2000100000400800000002007efbdff9f77f800000120f000100000400801000002007effddf9f77fec0000120f5004100010420841000002003ef7def8d77bec0000120f000100000400801000002003effdff9f37fec0000120f00007fcffdf7b7f40000200000010000040080000120f00000000040080100000200001fdff9f77dec0000120f330000001000004000000030000004ffdf7bff40000220f005bbbddfcf3f5340000011f233000801002004000000002007776efddf3bf000000120f344000010020040080000002007f6fcdfdb7b7f40000120f000100200000801000002007effcff9f77fee0000020f2342400080100200400000000200777eefddb3bf760000120f3444001f7feffdf5bfb60000210f300000400008000880000300003beffd77bb760000220f007df7cff935fbfe0000011f = true := by decide +kernel
  have h56 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 54 55 0x222000200020841080000002007de7bdf5b6f7000000120f000200000801000000002007dfdbff5f6ffc00000120f1000300200801803000002007cff9bf1f67fc80000120f007dffbef5f6ffd80000100020000080100200000020f001002000000010000002006ffdbfbdf7fef80000020f34007dffbfd5f6ffd80000100000000080100000000020f000400800002004000001007bff3fedf5ffb80000020f3000200040081102000002007ddfbbf576efd80000120f300008010000040080000300005faffdf7aff00000220f3000000100000400800003000000affdf7bfe00000220f0077b5ba85f7ef680000011f = true := by decide +kernel
  have h57 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 55 57 0x3005ffefffdd400000000114f20008000020040000000020077deffddf3fc000000120f4000c008030060000000020073fa7fcdf1ff000000120f50008000020040000000020077feefddf3ff600000120f0008400821042080000020077bef75cf3df600000120f3000000400001002000002007dfebff5f6ffc00000020f3500000020240480000000200001edfd9f37d600000120f000000100080408000003000002effd77bf200000220f005ddaef75f7bda00000011f000440081100000000002005bbf77ecf400000000120f224002404009002020000002005bf97f6de5fd800000120f000200400001002000001007dff3ff5f6ffd00000020f007ffb7ff9f7fef00000200000400000001000000023f4000400001000000000002001bff7fedf5ffb00000120f20000002014028050000020000ff5fe9f56fa00000120f00007d7fbdf7f6f00000300000200400001000000220f004ffd7ff1f5c7f00000011f = true := by decide +kernel
  have h58 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 57 59 0x2200300200c010030000002004ff1ff3de7fc000000120f00300200c010030000002004ff8ff3de7fc800000120f002000000010020000002005ffbff7de7fd800000020f4007ffbffddf7fe800000213f4007ffbffedf7fe800000213f00280100a0100280000020017faff5de3fd000000120f000000008010020000002001ffbff7de5fd800000120f2000000008010020000002000003ff7de7fd000000120f005df2ff4df0ff000000011f22001000004000010000002006ff5ffbdf7fe000000120f001000004000010000002006ffcffbdf7fec00000120f000020000080100000002007fddfbfd77efc00000020f007ffdffdcf7ff400000100000000010000800000023f2200000010000040000000300001deffdf7bdc00000220f400000dffbdf7fec00000110f003f74fbcdf77cc00000011f = true := by decide +kernel
  have h59 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 59 60 0x2221004010020060000000002003f67fcfd97f0000000120f007394e739c6700000002000c2318c43188000000121f3000040090120240000002003fa7f6fcd7da000000120f000040010000000000003004000080120240000002003fb5f6fcd7db000000130f000040000100200000002007fb7f7fcf7df000000020f007ff3ffbdf7fe000000200000400000001000000023f30000010000040000000020077f6ffddf3ff000000020f000200400001000000002007df7bff5f6ff000000020f314003ff7fefdd7fb000000110f3000090100000400000003001f47effdf5bf000000220f3003325f795d5fe000000011f = true := by decide +kernel
  have h60 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 60 62 0x21000000040000100000002007f9ffbfd77e8000000120f000000040080100000002007fd7fbfd77ec000000120f2002004048080100000002005fdb7b7d67ec000000120f2002004000010000000002005fdbff7de7fc000000020f000000040080100000002007fdffbfd57ec000000120f13000040040100300000002007f9ff3fc67cc000000120f00008010000040000000300015feffdf79c000000220f006f977e7dc7dc000000011f24000000020040000000002007fedfdfdb7f6000000120f007fefeff5f7fa000000100000000080004000000023f11000500020001400000002007aefbd7dd6be000000023f007feffdedb7f6000000100000002004008000000020f000000020040080000002007feffdfd37f6000000120f4000000020040000000002007feffdfd97f6000000120f003f6feffdf3be000000200008010000040000000120f00016feffdf79e000000200008010000040000000120f00000410008040000000300000beffd77bc000000220f006fedef6d53dc000000011f = true := by decide +kernel
  have h61 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 62 63 0x10077bffff5f700000000114f34007dbff7fcf7c0000000110f4001002084100000000002006fb9f7bcf7d8000000120f111007eafef55f7a8000000100001000280010000000023f002ea0155003a8000000100511fe8adf450000000023f007fbbffedf7f8000000200000400000000000000123f000100280500a00000002007ebfd7f0f758000000120f000220440901300000002007d9fb3f466c8000000100000008008000000000030f000200480901200000002003dbfb7f4f2d8000000120f000000080100200000002001fbff7fcf5d8000000120f0000000801002000000020000bff7fcf7c8000000120f0075bbede5e1e8000000011f = true := by decide +kernel
  have h62 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 63 65 0x20084210840000000020056f7bded7300000000121f1002000008410800000002005efbdf79e760000000120f150040e8807450200000001003e175f09a780000000023f21007efbfdfdf7e0000000213f140064ad324491200000001001a52cd296680000000023f2002008421084200000002005ef7bded53c0000000121f1000040200500a00000002007ebfd7f8e740000000120f1000000000400800000002000effdff9f660000000120f0076fbd5ed86e0000000011f1003f7feffdf000000000110f34007e7feffdf7a0000000110f2007f7ffdbdf7d0000000100000000400020000000023f2007f7bffedf7f0000000213f14007f7feffcf7b0000000110f132007f7feffdc7b0000000210f1300077feffdf730000000210f3003e7ff9ecd730000000011f = true := by decide +kernel
  have h63 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 65 67 0x1004008011022000000002003bd77eedd580000000120f2001080084014000000002002b7fd7bde380000000023f001980c8c06600000000100627f333d9180000000023f1007bfbfdfdf780000000213f1007bffff5df780000000114f006b5ad6b1a50000000010010a529485280000000021f4000000801000000000002007bff7fecf580000000120f10000028040020000000020003fd7fadf500000000120f007bdfd9d8f700000000011f004010842100400000002003daf7bdcf780000000121f20000014028050000000020075f6bfd5f2c0000000120f2007dff77bde7c0000000100000080401000000000024f2007dfbfdfdf7c0000000213f007dfffeedf740000000100000001000080000000023f006118c631044000000020018c6318c6300000000100042108401080000000031f004010842100400000002003def7bdce780000000121f007db7e5ed67c0000000011f = true := by decide +kernel
  have h64 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,41),(2,35)] 0 0 66 0x100755feffdf70000000020000a000000000000000020f4140076ffdff97700000000010f100777feffdf700000000210f140077bffdfde700000000011f10077dffefdf700000000011f131100005002c0160000000020067a77d39e100000000021f1210037fdffedf700000000011f220057fefff5f700000000011f11100227903c896000000002005586ec356100000000021f0003301180c40000000020074cfe67d3300000000021f10077ffbbfdf700000000211f11220077efff7df300000000011f110060330188040000000020017ccfe65f300000000021f0002004000010000000020075ffbff5f600000000020f11410077dffbfd7700000000010f11100220110088000000000200557eebf55700000000021f00777feffde700000000200008010000000000000020f440037feffddf300000000010f33 = true := by decide +kernel
  have h65 : Cheap.hRange 36 7 [11,13,5,7,17,19,29,31] 4 [(23,67),(3,41),(2,35)] 0 66 71 0x110037fdffedf000000000011f100467de3e9f40000000020010821c140000000000020f31111111300277d3be9d600000000211f1440073ff7fedf500000000010f = true := by decide +kernel
  have h66 : Free.Cover 36 ([(23,67),(3,41),(2,35)].map (Fast.decS 36)) [11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h64)).app ((Cheap.HC.of h65))) (Cheap.CC.zero (N := 36) (st := [(23,67),(3,41),(2,35)]) (U := [11,13,5,7,17,19,29,31]) (m := 4) (q := 17) (rest := [11,13,5,7,19,29,31]) rfl)
  have h67 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (st := [(3,41),(2,35)]) (mask := 0) (j := 67) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl h66
  have h68 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 68 69 0x2004000000000002006efdffbdf600000000120f1006fbbfffdf600000000213f10008000100000000000020067d5fcf9b600000000100002200044000000000034f14006ffbf7fdf200000000113f000658c32d600000000010069a53cd09600000000023f2006f3e6aa9f60000000020000c115440000000000020f220001e080f040000000001002e1f5f0da600000000023f1006ffff5fdf600000000114f2006ffbfefdf600000000213f2006ffbfff5f600000000213f110048297b01260000000020027d604f8c000000000024f00218c631846000000002004e739ce53000000000121f11000022000080000000002006fddfbbd5600000000120f000202404800000000002002dfdbfb5f200000000120f006eb156f15200000000011f = true := by decide +kernel
  have h69 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 0 [(3,41),(2,35)] 0 69 71 0x1110037f7f7fcf000000000114f1000008000100000000002003df7f7fcf000000000124f1003fbbfffdf000000000213f003ffddffde000000000100000020001000000000023f003fffdbfde000000000100000020001000000000023f1003ffbfdfdf000000000213f2003ffbff7df000000000213f003fdff7e9f000000000100002008040000000000024f0035bdf96df000000000011f0004000480000000000020059fffb7df400000000124f0007130399800000000010058ccfc647400000000023f000000240004000000002005fefdbfdf000000000124f11111000111c088e0000000001005e263f111400000000023f005ffbfffdf400000000213f1005ffefbfdf400000000114f1005ffff3fdf400000000114f11005feffbf5f400000000114f000008040100000000002005ff7fbfc7400000000124f005dc2f7f57400000000011f = true := by decide +kernel
  have h70 : Free.Cover 36 ([(3,41),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app (((Cheap.HC.of h8)).app ((h14).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app (((Cheap.HC.of h19)).app ((h24).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app (((Cheap.HC.of h34)).app ((h39).app (((Cheap.HC.of h40)).app (((Cheap.HC.of h41)).app ((h47).app (((Cheap.HC.of h48)).app (((Cheap.HC.of h49)).app (((Cheap.HC.of h50)).app (((Cheap.HC.of h51)).app (((Cheap.HC.of h52)).app (((Cheap.HC.of h53)).app (((Cheap.HC.of h54)).app (((Cheap.HC.of h55)).app (((Cheap.HC.of h56)).app (((Cheap.HC.of h57)).app (((Cheap.HC.of h58)).app (((Cheap.HC.of h59)).app (((Cheap.HC.of h60)).app (((Cheap.HC.of h61)).app (((Cheap.HC.of h62)).app (((Cheap.HC.of h63)).app ((h67).app (((Cheap.HC.of h68)).app ((Cheap.HC.of h69))))))))))))))))))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,41),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 0) (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h70
  exact h70

theorem seed41 : checkOwnerSeed 36 41 = true :=
  Free.cover_seed r36 (by decide) top41

set_option maxHeartbeats 0 in
abbrev top42 : Free.Cover 36 (Cert.seedSt 36 42) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 0 9 0x1000000000af7fdfffe80213f33131000000000bf7ffeefe80314f0000000009f3e7cd9e00300000000020418306080022f1155000000000bf7efdf3e00312f31155000000000bf7efdfba00212f000000000001000000802000000000ad6f5ad6a00122f10000000002210843100030000000000d6f7bcef00222f1111120000000000212840100030000000003d6d7bd6f00222f10000000000210802100030000000003d6f7bded00222f30000000000f6f87f7c00114f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 9 11 0x1111000000000021084210803000000003bd6f7b5eb00222f1000000002100421080002000000001af7bdef5b80122f3000000003be3bdf5da80114f000000000bf7efdfbc00300000000000010204000022f5000000001bb7fffbfd80313f000000000001084210803000000001bd6f7bded00021f1000000000000002001003000000001bf3ffdffc80020f2000000001bf5ffbffd80310f2000000001bf6ffbffd80310f11111111111000000001bf6fef7fd80010f12110000000002b5a963188030000000009425294a500021f0000000002040810000030000000019f3f7efdd80022f5000000001bf7fffbed80313f5000000001bf7fffbf580313f51155000000001294a5294800300000000086318c63180021f0000000008421084200030000000003b5ef7bdc80021f0000000000210842100030000000003d6f7bded00021f000000000b8010570000210f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 11 14 0x34300000000000020010000300000001fbf79ffedf80221f000000008a245123890030000000171d38edc5680021f00000001fbf7defedf80200000000000020010000021f30000000043623b01d880300000001b895c4ee0700021f115500000001fbf7efdd9f00212f311110000000018b162c58b002000000002142952a5080122f000000000001080000802000000015bd696adcb00122f100000000bbf7fffbe800313f00000000100040810200300000000ebd7bf7eed80022f111100000000200100000000300000000dbf6fff7ef80020f15200000000fbf7efdfaf00312f1000000000001084200803000000000bd6f7bdee00221f0000000038011070020020000000083d66507ac80120f115000000005bf7efdfb400212f330000000043022811c08030000000038f5c7ee3700021f34330000000000a0425021003000000000357bdafd600223f00000000000080c000002000000005bd6672de700122f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 14 18 0x8021084010803000000017bd6f7bdcf00222f0000001ffbf7fffddf80116f30000000842108420080020000000799e77bdef400122f1110000000080210842108030000000f7bd6f7b8ef00222f000000077bd6f7bc6f00200000000802108421080122f220000000ddbf6edfa7680114f143000000008000004000003000000017bd477bd4e00200000000002180021080032f00000007fbf7ffff5f80116f333300000000020020018000300000003f9f7cffe3f80021f4000000037bf6ebfe9d80300000000800110012200024f000000002841620b1000300000003d3b69d74af80221f3333000000027bd6e33daf00112f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 18 20 0x4333300000026013009814c00300000059fac7d676b380221f343515520000000c58b162c58b00300000011a3468d103400222f30000000010010000008020000002b6bd6d5b5ef00122f3333350000002ffbf7fefbff80313f0000000000000200010030000003ffbf7fdbbfe80223f0000001dfbf7efd9bf00200000002000010204080122f30000000000010000008020000002d7bd6f6b9ef00122f = true := by decide +kernel
  have h6 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,20),(3,42),(2,35)] 1 1926966776017152 0x6d890ea2db1001 = true := by decide +kernel
  have h7 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,20),(3,42),(2,35)] 1926966776017152 := Cheap.CC.cast (Cheap.CC.of h6) (by decide)
  have h8 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,20),(3,42),(2,35)] 1926966776017152 0 71 0x4410000001880010c4000003000000c77bd6f3ac0000222f444550000008001404000a40020000007bdab7bdef5800022f000000284010942108003000000d7b9e76bcef780022f1330000007bdae3bdef7180300000084201042008800222f3000000210806108403003000000def3b1ef6bdc80022f000000108001084210803000000ef7bd6f7adef00022f000000421080210842003000000bdeb73dee7bd80022f000000210a40108521003000000def1b5ef6ade80022f41000000084210802108003000000f7b9e77bcef780022f000000421084200842003000000bdeb73dee7bd80022f0000007bdaf7bd6f7b80300000084210042008400022f2000000108021080210801000000ef7bd6f7adeb00022f0000001bdaf7bded7b80300000004210042008400022f00000002108421080200100000001eb73dee7bd80022f333113000000001af7bdef7b80012f1000000001080212840003000000000b73dec7bd80022f3000000000234ad6b1a0030000000001c25284e500022f = true := by decide +kernel
  have h9 : Free.Cover 36 ([(11,20),(3,42),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h8)) h7
  have h10 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,42),(2,35)]) (mask := 0) (j := 20) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h9
  have h11 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 21 23 0x34454555000002fdebf7ef9fbe00212f00000282e34177a0bb0030000017d10b6881f4400223f33000002fdfbf7e79fbf00300000102000010204080122f415530000007dfbf7ef97bf00212f0000003dfbf7ef9bbf00300000002000010204080122f333000001ef63d6f7b1ef00112f35000001fdfbf7fddfc000213f321000001efdbf7ffdbfc00313f551530000002c58b162c58b003000000d1a2468d1a3400222f334120000017ffbf7dedeff80211f35153000000fdfbf7efcfbf00212f51330000001dfbf7efddbf00312f4153000000003bf7efdfbb00212f3000000000020000010002000001ed5ad6f68d6b00122f = true := by decide +kernel
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 23 25 0x33330000016f18b78c5bc000300000690a34070a43800200000800000002000000133f000005882841620b1000300000a77d3b61cf4ef80221f00000080000020010000300000f7ffbf7cefeff80221f330000016f18b78c5bc600300000090e34070843880200000000000002000100133f300000200002100001080200000ccf3bd6669def00122f3333355000007effaf7ff7bff80313f33000007e07b03b81fc08030000001f80f407603f00021f420000077ffbf7df7eff80211f430000001dfbf7ef5dbf00200000002000010204080122f00000000004200084000300000007fbb5ff773f80124f320000001000040800020020000052b7ad2953d6d00122f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 25 28 0x40a6013021800000300003d59fac7d6400000221f433300000080000020010000300007f7ffbf797feff80221f3300000000010000a0010030000000002f7f75ffe00124f00004000002000001000200003d6f7bd6b7bdef00122f333334330000001ffbf7fbfcff80314f3300000002808001404000200003d6d7b56b2bdaf00122f33343000017fffbd7fdfffe80213f00001ffefbf6fdbffd80300000001000000400200021f55000003effbf7fdbbff80313f30000001feaf7fdddff80100000000010000200000024f3200000010000008000000200001deb7bd6f5bdef00122f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 28 30 0x400017f7ffbf7d0000000211f340001fb7ffbf7df800000211f3330000128010048025000030001cd7e6bf35f9af000200002001000000400000131f230001dffffbb7df7fff80214f3430001ff7ffbf5dffeff80211f3430001ff7ffbf75ffeff80211f3000001010020000404003000002fefbd7dfbbfb80124f0000000102200044040030000001ef9d7dfb9fb80124f423000000000bf7dffefe80314f2000138ef7b9457bdce00112f3330000008000002001000030000ff7bfbf7cffe8000221f330000040800000008000040000fbf7dbf6eff7fc00020f000000010000000202001000003fefbf6efbdfd80020f0000fbbfdbf66fbfee80300000440000080001100020f3300001ffffbf7ed7fff80214f34330000bdeb7bd6e5bdef00112f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 30 31 0x300006210803108400000300039d6f7bc6b7b00000222f440003ff5ffbf79ffc0000211f4430003ff7bfbf79ffe8000211f10000210842008421080020003def7b9e73bdef780022f0002108421000210840020001ef7bdaf5bdef7b80122f320000000200400000080030000007dfbb7bff7f780124f220003f75bfba5bdd6fe80114f = true := by decide +kernel
  have h16 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,31),(3,42),(2,35)] 1 139134527288614471296 0x78ae1236715c246801 = true := by decide +kernel
  have h17 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,31),(3,42),(2,35)] 139134527288614471296 := Cheap.CC.cast (Cheap.CC.of h16) (by decide)
  have h18 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,31),(3,42),(2,35)] 139134527288614471296 0 49 0x1ef3b58f71dee7000300021084210042108000100040040020020010000032f0004210802100421080030003def7b9e77bdef000022f0001085200842908420010006f7adeb7356f7bc00022f130005ef7a52f73d2f7b00300021085210042908400122f21530005ef73ca7739e77b80300021084210042108400122f0004210842000421080030000040000020000010010003daf7b9e57bdef680032f0002108421000210840010001ef7bdaf73def7b80022f0001def6b9e75b5ef780100002109421004a10800022f00002508421204210900300005af7b9e573def680122f00000f7bdaf73def7b80300001084210040108400122f0000017bdaf73dcf7b80300000084210042108400122f000000bffbf77feeff80300000040000000010000125f3100000000421000210800300000077b9e77bd6f780122f30000003ffbf77ffaff80315f0000000bdaf73dee7b80300000004210042108400122f00000000421014210800300000007b9e76bde7780122f3100000000021004030800300000001b9e77bdcd780122f00000000fbf77fffef80015f0000000042110421008030000000039e67bdef700122f000000000af73def7a80300000000010042108400122f = true := by decide +kernel
  have h19 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,31),(3,42),(2,35)] 139134527288614471296 49 71 0x440007bf7ffbf758000000211f0007db7fdbf65c000000200000480200120000000021f000000c002003000000030007ef3ff9f74e000000221f0001404a22511280000020006bbb5d9a66d000000021f000010c082043020000030007ee3f79f34fc00000221f0000420080210842000030007bdef7bd677bc0000222f0005ef73daf73def0000300021084210042100000222f0000421088210846000030007bdeb73d677b98000222f0000400000200000000030003184431842318c00020004a7b9ca535ce70000032f = true := by decide +kernel
  have h20 : Free.Cover 36 ([(11,31),(3,42),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h18)).app ((Cheap.HC.of h19))) h17
  have h21 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,42),(2,35)]) (mask := 0) (j := 31) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h20
  have h22 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 32 36 0x10037f7fffbf300000000213f4003f9ffffbf3f8000000214f3332243002fff7f7bf3dffef000211f334000003bffbf3ffbeff80300000040000000010000124f0000000000000080800030000001ffbf3ff7d7f80124f3430037b5ef7bd2f7bded00112f3000000013984739cc700200000000c2318c631880122f001ffffffbf5ffffdf80116f3334000fd7fffbf6fc000000213f33323000fdffff3f6ff7fff00214f000400088000100022003000193d43232864f50802000a6c23498469b08d00134f3455000ff7fffbe6fdfffe80213f333300000037fbf6fffbdf80114f300000001fbf6ffffdf80114f421000000000002000060003000000006bf4fdff9780124f300071def7386f7b9c700112f = true := by decide +kernel
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 36 38 0x41002fff7ffbd000000000211f3333323007fdfffdbd7ff7ffc00214f300002000000000800000300005ffffbd7f77fff80224f44330000000001d3e7cf9f00300000000020418306000122f0037bdef5bd6f7adef00112f33333333006fff7ff9e7dffeff80200100080000020010000121f34455000fff7ffbe5dffeff80211f3400002000000000800000300001ffffbe7fb7fff80224f330000000dfbe6fdfe7e80200000002000102008100123f00000000a942a54a850030000000052a55ab56a80122f000000000be7efdfbe00200000000000010204080122f30073b9e779c4f3bcee00112f = true := by decide +kernel
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 38 40 0x1111100000001f977fcffde00214f007ffffffb77ffffdf80116f33444006ffb7ffbb7df800000211f333007fdefffbb7ff600000214f3244006fff5ffbb7dffc0000211f333000fff7ffbb5dffeff80200100080000020010000121f3320007dffffbb77f7fff80214f00006c2bc98559b0af003000193d43232864f5080224f45520000dffefbb7efbffd80311f3000000000000020001003000003fffbb7fdbffe80223f34430077b88f7b9447bdee00112f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 40 43 0x4314450000000079d6f73ccf00200000000002108001080022f007ffffff9f7ffffdf80116f33333006fff6ffaf7dffe0000200100080000020000000121f325007fdfffbaf7ff7ff800214f001000800000200100003006fff7ffab7dffeff80221f34425006fff7ffae7dffeff80211f33355000001effaf7ffdbff80313f3434400771def3a86f79dc700112f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 43 44 0x3333333342001e4c2bc1857930af0020001b3c4327086cf1000124f3330000000000000200010030000003ff3f7fdfbfe00223f3440067b9ef73d4f7b9ee00112f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 44 45 0x333333330014c0a60130298140003006b3f58eac7d67ea000221f006b3f596ac7d67eb00020014c0a6013029814000121f35007fdfffebb7ff7ffe00214f3000080840010820210003001e4c2bc9857930ae00200013350226004cd4000134f3320007dfffebf77f7ffe00214f300002000000000800000300001fffebf7fb7ffe00224f44311500000001a3468d1a140030000000048b162c58a00222f3007738e66b94733dce00112f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 45 48 0x34007dffff7bf7fff7f000110f3333007fdfdfbbf7ff7c0000200002000000000800000124f3006fff7ebbf7dffee000200100080000020010000121f3006fff7fb9f7dffef800200100080000020010000121f330000008000002001000030000ff7fbbf7cffef800221f332000003943272864e500030000042b89857930a800224f30000001cb9f3e7cd9800300000003020418306000122f51550000000dbbf7efdeb800312f40073bdce39d6e73ce800112f3333333312002193d41232864f50002005e6c0bc98179b02c00124f330000080000000200000030000f7ffdbf7edfffc00223f43311500000001dbf7efdf9c00312f300773dcf5b96e7bdcc00112f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 48 53 0x3333345000fff6ffbf6dffe0000211f3340077bdef7bd6f7bc0000112f320000421080210840000030077bd677bd6f7b00000221f33006fff77fbf7dffe0000111f3333332007fdffbfbd7ff7f8000214f33440077bdeb7bd6f7bd8000112f2233333300000080000020010000300000f7dfbf7defec000221f340077bded7bd6f6bdc000112f2223350021084240842128400020056f7bcab73ded5a000022f340008021080000842000030007bdee7bd6f7bde000022f00004230802110420000300003dce7bd6e7bde000222f3000000008021884200003000000067bd677bd6000222f007bd7fcebf6f5ff6000114f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 53 54 0x30077ffdffbf300000000114f3007bdfdffbf780000000214f3130079ffdf7bf3c0000000114f3003f5eddfbf7ec000000200408102000010000000122f44007ff5dffbf7fdc00000213f33155003f7eddfbf7efc00000212f24006fff5ffbf7dff00000211f215005012809004a02000003002fcd1e6bf35f980000221f35007fdfcffbf7ff7c0000214f244002105082841420800003004efa53d3b69df40000221f3444006fff5ff9f7dffc0000211f344006fff5ffaf7dffc0000211f3003101880840620000003004efa57d3a69df40000200000400200100080000131f000fff5ffbf6dffc0000200000080000020000000121f3445500077eddfbf76fdc0000212f0000008000002000000030003ff5ffbf79ffc0000221f4550000128090048024000030001cd5e6bf35f980000221f43411500000188084060000000300001a57d3b69df40000221f400719c0b78c605bc0000112f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 54 64 0x31100377efdfbf700000000212f414006e7f7ffbf7c0000000211f3333414006f7f7ffb77d0000000211f3300763def7b56f0000000112f2007f9ffffbf7f8000000115f3333333300779def7bd6f4000000112f33007fe7fffbf7fc000000114f2333333330077b9ef7bd6f7800000112f3007dfdfffbf7ffc00000110f3007dfefffbf7ffe00000110f3006fdf7ffbf600000000214f3002000240014800000003005f7f5bfbe370000000124f3333000200000000080000002007dff7fbbf7f7f00000024f006fff7ff3f7dff00000200100000000020000000021f34006fff7ffbb7dff00000211f3333400673d6f3396f7900000112f2001004210842100000002006f7b9ef3b5e0000000022f3006fff3f7bf7dff80000200100080000020000000021f1420003ff3ffbf79ff80000211f33007e77bf3bf79df80000114f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,42),(2,35)] 0 64 71 0x3003dfffffbf000000000110f3333330057bdef7bd400000000112f10067f7fffbf600000000213f333330067bdef7bd600000000112f23007bdffffbf780000000115f33333330075bdef7bd6c0000000112f410066ff7ffbf700000000211f001000800000000000003006cff7ffbf7c0000000221f444006e7f7ffbf7c0000000211f3007e9ffffbf7e0000000214f003e76fdfbf7e0000000200408102000000000000022f4007edbfffbf7e0000000214f3006efe7ffbf7c0000000200100080000020000000021f0010080040022000000030064f72fb975c00000002000a0050028000000000031f3007effdffbf3e0000000014f006eff6ffbf7c0000000200100080000020000000021f006eff7bfbf7c0000000200100080000020000000021f3001000800000200000003006eff7ffaf7c0000000221f444006eff7ffbb7c0000000211f3411003e7efdfbf3e0000000212f4001edffffbf5e0000000214f3450006ff7ffbf740000000211f51100027efdfbf7a0000000212f0074304b7a9020000000112f = true := by decide +kernel
  have h33 : Free.Cover 36 ([(3,42),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app ((h10).app (((Cheap.HC.of h11)).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app ((h21).app (((Cheap.HC.of h22)).app (((Cheap.HC.of h23)).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app ((Cheap.HC.of h32)))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,42),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h33
  exact h33

theorem seed42 : checkOwnerSeed 36 42 = true :=
  Free.cover_seed r36 (by decide) top42

set_option maxHeartbeats 0 in
abbrev top43 : Free.Cover 36 (Cert.seedSt 36 43) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 0 10 0x1166cd9b3400300000000048112244800200000000001020408100132f50000000017f5ffffbd00014f0000000017f7effffd00014f4310000000017f7ffeefd00314f0000000017f7fffefd00014f30000000000500004280020000000015a5ed6ad400122f4330000000007f7ff9ffc00300000000000000400200021f0000000007e7dfbb7e00200000000001020408000022f5115000000000376eddb3600300000000008102040800022f30000000000001080000020000000006b5ef5b5e00122f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 10 11 0x511150000000016f7bdef7800311f0000000006f7bdef7a00300000000210042108000021f50000000035f7fffbfb00313f511150000000016f7bdef7b00311f000000001004210842003000000002773def7b900021f5511110000000016b7bdef7b00311f111110000000002000800800030000000035f7e7ff7b00020f22000000003777fbffdb00010f111110000000010008000000030000000027f77ffbfb00020f0000000037f7ffbdf900300000000000000400200020f0000000002108420080030000000035e77bdef300021f551110000000016f7bdef7b00311f10000000004210842000030000000033d6f7bdeb00021f51550000000033f7efdfb300312f00000000041189082300210f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 11 13 0x300000000000040020000300000000f7f3bffdef00221f1500000000a2d416a8a5003000000005522e9174800021f00000000f7f7b7fdef00200000000000040020000021f00000000000040020000300000000f7f7befdef00221f1200000000c0c6063021003000000003721f94fca00021f3310000000017f7fbffed00213f00000000002230000100200000000f790c67bcc00122f111510000000037d5ffeaf000313f0000000000102040810030000000076e7dfbf7600222f10000000077e7fffbf700313f50000000077f3fffbf700313f0000000077f7dfbff500300000000000000400200021f310000000077f7f6fff700214f000000003445a02d110030000000043b25dd2e600021f30000000027753bc9d7002000000005082c4162000021f0000000077f7fffbf700313f450000000017f7fffbf500313f0000000000430000210020000000036a0c55b5400122f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 13 16 0x300000004113264c9100030000000346851a346000200000000204081020000132f5111300000001b366cd9b3600300000002440112244800222f200000007f7f7dffe7f00314f3300000007f7f7bfbd7f00200000000000040020000021f3111300000001b366cd9b3600300000002448112240800222f000000000043000021002000000067734cf3b1e00122f400000000001020408000300000003b7e7dfbf3800222f00000000001020408100300000003f6e7dfbf3e00222f3300000003f7f7bfddbf00200000000000040020000021f00000003f7e7dfbb3e00200000000001020408100122f4300000000000210000100200000002b6b5ef5b1e00122f451150000000173f7efdf9000312f3500000001f7d7fffbdf00313f300000001f7f7feffdf00014f35200000000f7f7ffbfdd00311f3500000000f7f7fffbcf00313f0000000007e7dfbf5e00200000000001020408000122f000000000080100040002000000007715ee3b8e00122f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 16 18 0x4550000000bf7f7fff98000313f30000000fb7f7fff9f800300000010000000040000123f4551150000000d50b56ad5ab00300000010a14285081400222f550000000ff6f7fff9ff00313f330000001ef7f7fbbdfd00300000001000000400200021f430000000ff7f7ffd9ff00300000010000000040000123f550000000ff7f7ffe9ff00313f10000000ff7f7fefcff00214f00000004001020400100300000003f7e7dfbd7e00222f310000000037e7dffdfb00114f30000000000500004280020000001294a5e9485200122f350000000ff777fffaff00313f0000000ff7b7fffeff00314f0000000ef7f3ffbefd00300000001000000400200021f3300000008f1c78a3c7100300000007063071c28e00021f500000003f7f7fffabf00313f310000000037f7fefefb00214f1000000000000a000140030000000017f75bfee900124f300000001800008c400002000000067731e33a9800122f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 18 19 0x430000000400102040800030000003bd7e7dfbb7c00222f50000002ff5f7fffbff00313f3340000003ff7f7bbf9ff00200000000000040020000021f0000000400102040810030000003bf7e7dfab7e00222f0000000ff7f7fffaff00313f30000000002201040020030000000035d7efbbf900124f300000001000090800000200000016d5b52b6ada00122f = true := by decide +kernel
  have h7 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 19 21 0x333333000000000101002020003000000000676ffcfde00124f000000000040000420002000000def7b5ef6bde00122f500000077f7f7fbf70000213f40000000400102040800030000007bb7e7dfb77800222f430000003fe7e7fdf6ff00300000040100002010000024f30000003821c10a007000300000047d636f1f78f00021f5500000000220015000a00300000067d5f3e8f1f500200000008000400020000033f55150000007df3f7efd7bf00312f51111300000019b366cd933600300000022448112204800222f00000007f7f7fff37f00300000000000000040000223f311110000000003060c10300030000000070f1e3c78700122f0000000002500042000030000000035a7ffb5fb00124f300000021000010800000200000052b6a5e9535200122f = true := by decide +kernel
  have h8 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,21),(3,43),(2,35)] 1 7935320714338816 0x1c3121d45b62001 = true := by decide +kernel
  have h9 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,21),(3,43),(2,35)] 7935320714338816 := Cheap.CC.cast (Cheap.CC.of h8) (by decide)
  have h10 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,21),(3,43),(2,35)] 7935320714338816 0 71 0x204102480000003000000dfb6f5b7c00000221f45000001aff7f7ffd80000314f45515000000fdf3f7efdf8000313f444000000108021084210003000001ef73d6f79def00022f3000001084050840028003000000f7b5a77bded700022f0000017bd677bdcf7b00300000084210042108400222f000000210002108421003000001def7b5ef5bde00022f000001084200840108003000000f7b5e77bdef700022f1510000017bd6f5bdcf7b00300000004210002108400022f0000017bd6f79dcf7b00300000084210042108400022f53510000013bd4f795ce7b003000000c0210060108400122f0000008521004090840010000017ad6f7bd4f7b00022f000000421084200842003000001bde773ded7bd00022f12000000310006180403003000001cef7b1e75bdc00222f0000002100421080210030000001ef7b5ef5bde00022f00000003d6f7bdcf7b00300000004210042100400122f310000000052100409000030000000025e77bd6f700122f0000000021004210800010000000016f7bdcf7b00022f0000000002108401080030000000005e77bdef600122f = true := by decide +kernel
  have h11 : Free.Cover 36 ([(11,21),(3,43),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h10)) h9
  have h12 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,43),(2,35)]) (mask := 0) (j := 21) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h11
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 22 24 0x5f9f7e7df3f4000200000204001020408000122f3441111000004f9b3e7cf1f3800300000102040010204000122f23000007bff6f7ff7eff00314f3000005fbf7e7de3f7e00200000204001020408100122f511113000000f9f3e7cf1f3e00300000102040010004000122f343000004200022100011002000003dcb695ee5b4e00122f4000002fef7f7ffa00000311f50000026507a4ca1f480030000019ab05335a0a000220f000000421080210842003000003bde773deb7bd00022f0000037bd6f79daf7b00300000084210042108400022f2000000210042108021003000003def7b5e73bde00222f000000210042108421003000003def7b5ed3bde00222f00000001004210842100300000006f7b5ef3b5e00222f3000002ffb7f3d5bf6f00117f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 24 26 0x100000040000000300001ebff7f7bdf80000221f000008481084250840003000017b5e773d8f78000022f400000f7bd677bdef7b00300001084210040108400222f00000421000210842100300001bdef7b5ed7bde00022f00000108420084210800300001ef7b5e779def700022f0000066100433004210030000019ef7b4cd7bde00222f00000031846318c2310010000000e7394e539ce00022f34200001fbdf327fd7be600117f3300000100000040020000300000effd7f7befdfc00221f5500000feff5f7fefbff00313f335500000feff7f7eefbff00313f450000002df7b6fedb7f00300000002004100208000123f0000000ff7f7fefeff00214f310000000007f7fcfffe00114f00000001000000800000200000bded5b5ee6ade00122f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 26 28 0x332300007fbff7b7f7feff00314f00000b105080c41620003000074efa77533e9df00221f32200000001000000840000200007bdef7b5e77bde00122f33344111130000264c113260c990003000011a346851a346000222f5500003fefd7f7fbfbfc00313f00003cf9f3e7cb9f3e0030000030600103060c100122f00000204001020408100300003dfbf5e7dbbf7e00222f000027a86475099ea1003000018579302f2615e00224f3341111330000024c9132608993003000001a346851a346800222f3000000fff7f7fbeffd00213f30000003ff7f7fbfaff00314f30000001fd7f7fbfdff00114f0000000ff7f7fbfeff00314f00000000204400088000300000003d7b3fbf73f00124f0000000020200804010020000000017d7f3fbfa00124f200000408104200082000200002bd64135eb209a00122f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 28 29 0x3310000810c006043000000300007eb3f597acf80000221f3330000020400102040800030000fdfbe7e7cfbf7e00222f000053288265014ca20030000acd77192eeb35d00124f230000ffbff7d7effeff00314f30000dfbef5f7cfbf7d00300002041020000408200021f5500000feff7f7eefbff00313f000007eff7f7ef7bff00300000010000000040000123f00000000c1100822030030000007f36e7e7d5fc00124f0000000880010000220030000001777f6effddd00124f300000000f7f7effeef00314f300008a1000450804220020000318ce390c671cc00122f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 29 30 0x33333440001fedff7f79ffc0000211f3332441350000fdfb77e7dfbf7000212f0001ffbde7f79ffef600300000042000040010800024f0001402d60058d00b50030000bfd293f252ff4a00124f00014001e0001d00070030000bffe1777c2fff800124f3430001bffff7d7deffff00214f4453000045022011408a0400300019afcd7e29f35f900221f4515530000356d12b48d5b4600300018a82c54142a0b100223f44300007fbff7f7d7feff00314f00000efdf3f7cedfbf00300000102040010204000122f4453130000003ef7f7dff6fb00114f3442300000000f7f7deffef00214f000000000080001004003000000001777dfeff900124f2000033cc6311c6318c00112f = true := by decide +kernel
  have h18 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 30 31 0x110080040000000030001eeff77f380000000221f40001004882441200000020002eeb775b3ac000000021f00008421004210840000300037bdcf7b5af7bc000222f0000421080210842100020003bdef73d6b7bdef00022f500008421000210802100100037bdef7b5af7bde00022f0001084210802108420020002f7bde7739ef7bd00022f1300008420004210042100300017bdef7b58f7bde00222f0000002100421080210030000001ef7b5af7bde00022f30000000021000210840020000000056f7bdef7300122f0001effdf3b39ffbe700117f = true := by decide +kernel
  have h19 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 31 32 0x333333334530007fefef7f73ffde000211f43000327a844f50c9ea00020004d853930273614c00124f22553000327a864f50c9ea10020004d851910233614600124f00049857930272615e002000167a824b5059ea000100020000400008000100034f34520003effff7f73bfffd00213f300001ffef7f77bbffd00300002001000000400200121f000000040000000010003000007fbf7f77f7fef00124f000000bff7f77feeff00300000040000000010000124f40000000440000800110030000000bb7f777feee00124f410000000037f77efffb00214f300036a56d5b52b6ada00112f = true := by decide +kernel
  have h20 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,32),(3,43),(2,35)] 1 278269054611588680960 0xf15c246d62b848d001 = true := by decide +kernel
  have h21 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,32),(3,43),(2,35)] 278269054611588680960 := Cheap.CC.cast (Cheap.CC.of h20) (by decide)
  have h22 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,32),(3,43),(2,35)] 278269054611588680960 0 50 0x213000004200002108400003000f7bdef7b4ef7bc000022f22000c601846300c631000300038de731c6f39ce000022f0009ce7284e63946700030006318d5310c6b98c00122f3000108420084210042002000ef7bde772def7bc00022f000210843000421884001000def7bc6f6bde77b00022f000def73c6d6b9e77b00300020084210042108000200001008100004080400032f200025214a5200a52940020005adeb52d675a96b00122f420002008421000210800010001ef7bd6f6bdef7b00022f430000c631846208c631003000039ca7394e539ce00122f000021484210a0210800100001eb7b5e65bdef700022f0000037bd6f6bdaf7b00300000084210042108400122f000001bff7f6ffdeff00300000040000000010000125f0000008421004200840010000007bd6f6bdef7b00022f3300000000001000020000300000077f7e6fff5df00125f00000008001000002000300000017f7e6fffddf00125f40000000284e6394633003000000017310c6b98c00122f00000001d6f6bdef5b00300000000210042108400122f30000000084000842000030000000073d6f7bdef00022f4 = true := by decide +kernel
  have h23 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,32),(3,43),(2,35)] 278269054611588680960 50 71 0x11008004400000003000f6eff77f2b0000000221f44000fbefff7f6b8000000211f44000008004002000000003000fd6ffb7f4bc000000221f000201100080440000003000df6eff776bb000000221f0008401084200840000030007bdef73d6f7800000022f000084010042108400003000f7bdef7b4ef780000222f0000420000200800000030008000084000042000020007bdef73d6f7bc0000032f2100088231844018c60000300000004000002000000200073dc27396e5390000132f11000210002100021080002000def7bd6f6bdef0000022f = true := by decide +kernel
  have h24 : Free.Cover 36 ([(11,32),(3,43),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h22)).app ((Cheap.HC.of h23))) h21
  have h25 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,43),(2,35)]) (mask := 0) (j := 32) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h24
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 33 34 0x340017bffff7f500000000214f33333323001fbfffe7f5fefffe00214f43001fbffff3f5feffff00214f3000ffefff7f4bffdff00200000100000040020000121f0001fefff7f59ffdff00200000100000040020000121f3000000100400000040003000007eff3f5ff7fbf00124f4330000001ff7f5fffcff00314f440007799ee3b4cf71de00112f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 34 36 0x333333333213000327a864f10c9ea0002003cd0571202f3415000124f23003fbfffd7f3fefffc00214f23003fbfffe7f3fefffe00214f23003fbffff3f3feffff00214f23003fbffff5f3feffff00214f430015c222b04057088a003002a3d9d4733a8f67500124f3343000001a800b10016a000200000257f742ffa95f00124f3000000fff7f3feefff00214f30000007ff7f3fef7ff00214f344300000003f7f3fffebf00314f300000001f7f3fffedf00314f400027bde4131ef209e00112f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 36 37 0x33333333333002004940082801250003005ffb6be7657fedae00124f002010a40204804290003005fef5bf1e37fbd6f00124f343007fbffff7c7feffff00214f3000010040200804010003000327a864e40c9ea1002000cc853910273214e00134f0000048000800012000030001fb7ff767dfedff00124f400000ffff7e7feffff00214f30000003ff7e7fff6ff00300000040000000010000124f343440047399ce384ce71ce00112f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 37 38 0x21084210800000002007bdef7b5c700000000022f00108c310046000000003006d73cef791c0000000222f0010842180c2000000003006e7bde7715e0000000222f004200842100420000002003def7bd6d7bc000000022f0011842180c210c000003006e7b5e7715ef300000222f000000010000008000003000421084010842108002007bdef6b5c77b5ef700032f000008000000000002003002100421080210840002001ef7bde753def7bd00032f0011842180c010c461003000e7bde7715ef3b9e00222f0001004250800128400020000080000040000020010000f7bda753ded7bd00032f000008421084200842003000007bde753def7bd00022f30000000000c210c461003000000003715ef3b9a00222f0078ef7ff5d1deffeb00117f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 38 39 0x333311004327a864b50c0000002003cd0179202f3000000124f333345007fefeff7b7fbfe0000213f3323007fbfff77b7fefff000214f005ffefff737bffdff00200200100000040020000121f4133005f9afcd786bf35f900200206103001040c20600121f003feffff7b3fbfffd00200001000000004000200123f300050208a000140822003000afdf757b6ebf7dd00124f00001a1003020068400030001e5eff4b5df97bf00124f344444500000003f7b7fffbbf00313f500000001f7b7fffedf00314f1111100000000f7a7dfbf6e00212f51110000000013b7efdfbd00312f0000000007a7dfbf7e00200000000001020408000122f006e318c7710c63b8c00112f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 39 40 0x3004f9afcd76600000000200206503201000000000121f3333333323007fbfffb777fefff800214f25007fbfffd777fefffc00214f00420a105002841420003001df4efa5753be9df00200200100000040020000131f4444004bee5f727397dcbe002001410a0840428214100121f005ffefff737bffdff00200200100000040020000121f332000400008000100002003000327a864750c9ea10020000d853130263614c00134f320003ffbff777bffeff00314f33000000000000040002003000001fff777fbdffd00223f55000000eff777ffebff00313f40000000400102040810030000000bf767dfbe7e00222f500000007f777ffff6f00310f4300297a5e94352f4a5e00112f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 40 41 0x33333333323007fbffdf6f7feffc000214f3223155004327a864f50c9ea0002001cd053820273414e00124f000d0b01a060342c060030072f4fe5297cbd3f900124f3005ffefff6d7bffdff00200200100000040020000121f3320007bffff6f77effff00214f350003bffff6f7beffff00214f400000204001020408100300000dfbf6e7debf7e00222f4550000006fe6f7f3f3f90030000000010000c000600123f343500000000f6f7fffbef00313f300473a5ce2952e71ce00112f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 41 42 0x1005ffefff5f400000000211f3440057fefff5f700000000211f005efefff5f7a0000000200200100000040000000121f3333330000960010c0025800003007f69ff6537fda7f000124f31007fbfffe5f7fefffe00214f005ffefff1f7bffdff00200200100000040020000121f002001000000400200003005ffefff577bffdff00221f300620b105082c41620003001df4efa5653be9df00221f34000007a864f50d9ea1003000018579102f0615e00224f440000000000000400020030000007ff5f7fbf7fd00223f5551111115200000039f1e7cf9b3e00312f4400000000001020408100300000001f5e7dfbf5e00222f111110000000071e7cf9f3600300000000040010204000122f300465bda6125ed319600112f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 42 45 0x31100000001004210842000300000000e735ee7b9e00222f007fffffe7f7ffffbe00116f33333333004222884051088a00002003ddd75b3a6f775c000124f335007fbfffb3f7fefff800214f35007fbffff2f7feffff00214f004327a860b50c9ea1002003cd8579302f3615e00124f004327a860d50c9ea1002003cc0579002f3015e00100001800030000600000034f332000fbffff3f6feffff00214f350001bffff3f7deffff00214f35500000feff3f7fefbff00313f355000001eff3f7ffdbff00313f4511500000001f3e7cf9f3e00300000004001020400100122f41111100000000f3e7dfbf6e00212f3006d399cb294ce5b4e00112f = true := by decide +kernel
  have h35 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 45 47 0x100000001021100408000300000002b5e6dfbf3800223f007fffffb7f7ffffb800116f33333333345500003fefd7f7fbfbfc00313f000003105082c41620003000004ef87753b69dc00221f551111151510000002dd3b76ed9b800312f500000001d7f7fffbdc00313f11110000000017e7dfbf7800212f006f6bd6d7b5eb7bd800112f = true := by decide +kernel
  have h36 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 47 48 0x33111006b7ffd67f600000000114f3333333335000c080101003020000030073f7be36f7cfdef000124f35007fbfff57f7fefff000214f005ffeff75f7bffdf000200200100000040020000021f006a7ded46b5a9f7b000100158212304256084000024f3344200003fef77f7fbfbf000313f35000001ff77f7fbdff000213f5000000ff77f7fbeff000213f0000003163c78f1a300030000000204001020400010000000c103060c18000032f44300296bd614b5eb4a5000112f = true := by decide +kernel
  have h37 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 48 51 0x33007dbffbf7f7c0000000214f33333445005ffefbb7f7bffd8000211f005ffefbf6f7bffd8000200200100000040020000021f3333000001ebf7f7ffdb8000300000010000000040000223f44006d7bdab6b5ef5b0000112f2233333344006f7bdcf7b5ef7bc000112f32330008000000002000000020077fbfef7f7df800000124f3244500420a105082841400003001df4eca7753be9c000221f00600b005002c01600003001df4ee27753be9c000200020010008004002000131f00620b105002c41620003001df4eea7753be9c000221f3001df4eea7553be9c0002006203101080c4062000100000800400200100000031f30000010000004002000030000fefef7f7affde000221f00000f82f7c17ee0a00030000007c0036801f4000223f3000003105082c41620003000000eea7753ba9c000221f300000000001020408000300000002f7e7dfbf2000222f4006e3bdc7715ee3b8000112f = true := by decide +kernel
  have h38 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 51 54 0x1005fbfdff7f400000000214f230077ffdff7f300000000114f43007ebfdff7f3e0000000114f333004bee5f72f397dc0000200101080040420200000100240100010048000000031f345005ffedfe7f7bffc0000211f345005ffedff3f7bffc0000211f004bee5f727397dc0000200100080040020000000100241100810448200000031f333315000003cff7f7ffb80000313f4400467bde6335ef300000112f2111002fbff5f7f000000000114f3002ffff7f7f600000000114f004002800051000000002003bfd77f7a680000000124f3324005f9af4d7e6bf200000200000400200100000000100006003001000c00000031f315002045022011408000003005f9a74d7e6bf300000221f33003411a08504682300003004bee5752f397dc0000221f004bee5770f397dc00002003411a0850468230000021f33320007bff7f7f77eff0000214f455000045022011008a0000300039af4d7e6bf350000221f3344100000007f7f7fffa0000313f002b7a56d5b52f6a0000112f = true := by decide +kernel
  have h39 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,54),(3,43),(2,35)] 1 312026746916659789824 0x10ea3db121d43800001 = true := by decide +kernel
  have h40 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,54),(3,43),(2,35)] 312026746916659789824 := Cheap.CC.cast (Cheap.CC.of h39) (by decide)
  have h41 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,54),(3,43),(2,35)] 312026746916659789824 0 71 0x2004f7b9ef7b400000000200108421004000000000122f0021080210840000000030056f7bde77300000000122f000021084210800000001007bdeb7b5e700000000022f12002108021084000000002005cf73de77380000000122f003cef3bd6f7a0000000300421084210040000000122f003def3bd6f7bc000000300420084210042000000122f00388021144210800000300477b9ee3b5ef000000222f000420084210842000002007bdeb7b5e77bc00000022f40021290a5094a52000003005ed635a7631ad00000122f001084210042108000003006f7b9cf7b5ef780000222f003def3b96f7bde80000300421084210042100000022f1000020000010000000002000481084040842000001007b5eb7b5a77bd80000032f0021290a5014a52800003000000040000020000002005ed6b1a76358d00000132f001084210002108000003006f7b9ef7b5ef780000222f000421084200842000003007bdeb7b5e77bd80000022f002108021080210800002001ef7bde773def00000022f001def3bd6f5bde80000300021084210042100000122f440001febff7f79ff80000211f00000100020050000000300007ebff5f7a7f80000221f00000108004040000000300001eb7f7b7bdf80000221f00000a045222901000003000005bba5d56ee80000021f000001000000400000003000002105282941000002000004afa5752b680000131f4 = true := by decide +kernel
  have h42 : Free.Cover 36 ([(11,54),(3,43),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h41)) h40
  have h43 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,43),(2,35)]) (mask := 0) (j := 54) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h42
  have h44 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 55 64 0x2330001020400102000000030002bdfbf7e798000000222f005fbefff7f7b8000000111f333005fdefff7f7bc000000111f21001085310046800000003006b724ef7b100000000221f007bf7fff7f7ff000000110f33000102040010200000003007ef1fbf7e7df000000222f3224001df0efa7753b800000200600b005002c0000000021f33000102040010200000003003ef9fbf7e3df800000222f3333006f73cef7b1e7000000112f33313001db4efa77538000000200220910408240000000121f33002201100080440000003001df4eda7753bc00000200400800500280000000031f33444001df4efa7553bc00000200420810508284000000021f3333006f39dcf795ee400000112f000040100002000000003000200004020000000002006dbeefb7d400000000134f1007f3efff7f7f0000000214f3333334000006fff7f7bf600000211f006f7adef7b5ef600000112f2130067ff7ef7e600000000114f33333333006f7b5ef7b5ef700000112f = true := by decide +kernel
  have h45 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 64 67 0x7bfffff7f780000000110f11000084210042000000003006d6bd6f7b400000000222f00080000040000000000300415ad6a1a540000000200342529525280000000132f40008021084210000000030075adef73d6c0000000022f006d5bdef7b5c0000000200108421004200000000122f001084210042000000003006d73def7b5c0000000222f0008401084210000000030075bdef73d6c0000000022f0018c6118463000000003004000002000000000002002539ce5394c0000000032f11003dab73d6d580000000300405480212240000000022f122001004200002000000003006d7bdef7b5c0000000022f120008401004200000000030075bdef73d6c0000000022f12001def73c6f780000000300601088100040000000222f002108420084000000002005cf7bde773c0000000022f001084210042000000003006d7bdef6b5c0000000222f11001084210042000000003006d6bd6f795c0000000222f000004002000000000002000dfbffd7f6c0000000021f1110005ef7996f700000000300001082200040000000222f3006d15c246d600000000117f0008401084210000000020076bdef73d6e0000000022f1444005edefef7e7a0000000200002001000000000000121f0000befdf7e780000000200004102001040000000121f007efdfbf7e7c0000000113f = true := by decide +kernel
  have h46 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,43),(2,35)] 0 67 71 0x21004f9afcd7e400000000200006403201000000000021f1005deffff7f400000000213f33000c086043000000000020053f69fb4f400000000021f1110043272864f4000000002001c5847830000000000024f3321001df4efa77400000000200420210108000000000021f1005feffff6f400000000213f3004d7a5eb6b400000000112f211140036fdfbf7e000000000212f3110020d8171302000000003004327a864f400000000224f41140072fdfbf7e700000000212f320077effff5f700000000014f330043ee5772f3000000002003411a0850400000000021f3121200579afcd7e600000000200204102001000000000021f41140076fdfbf5e700000000212f3300236bd6d5b500000000112f = true := by decide +kernel
  have h47 : Free.Cover 36 ([(3,43),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app (((Cheap.HC.of h6)).app (((Cheap.HC.of h7)).app ((h12).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app (((Cheap.HC.of h18)).app (((Cheap.HC.of h19)).app ((h25).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app (((Cheap.HC.of h34)).app (((Cheap.HC.of h35)).app (((Cheap.HC.of h36)).app (((Cheap.HC.of h37)).app (((Cheap.HC.of h38)).app ((h43).app (((Cheap.HC.of h44)).app (((Cheap.HC.of h45)).app ((Cheap.HC.of h46)))))))))))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,43),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h47
  exact h47

theorem seed43 : checkOwnerSeed 36 43 = true :=
  Free.cover_seed r36 (by decide) top43

set_option maxHeartbeats 0 in
abbrev top44 : Free.Cover 36 (Cert.seedSt 36 44) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 0 11 0x804210c42003000000002773def3b800022f000000000084210842003000000002f53def7b800222f1000000002ff3ffdffa00011f1111000000000421084010003000000002bd6f7bdea00022f1000000002f52f7ad7a00114f1000000000084010840003000000000b73def7bc00222f000000000004210840003000000000f73def7bc00222f000000000084218840003000000000f33de77bc00222f1111111000000000210802008003000000000de77bdef400022f000000000480240100003000000000b77dbfedc00021f3000000000b35b59ed800114f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 11 12 0x50000000046f7bdef7200300000000210042108000122f000000004af7bdef7200300000000210042108400022f000000002000421084002000000004ef7bdef7200022f1000000004214852942003000000002d6378d6b400122f10000000004c719ca72003000000006b10c6358400022f000000004ee7bdef7200300000000210042108400222f000000000080210842003000000006f73def7b400022f11222000000006bf7efdfb600313f111000000004ef7bde77200300000000010042008400100000000200000100000032f1000000004e321ce6100030000000021c56318e600022f31000000004ef7bdef6200300000000210002108400022f1000000000084300840003000000000f73cef7b400022f00000000624388f6c400117f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 12 15 0x3500000003cff7fffbbc00313f33300000000c6463221900030000000329b1cdce2e00021f300000000000020080000200000001cf73dee7bc00122f3200000001eff3ffff5e00014f00000001eff6ffffde00014f33311111111111111000000000081020408003000000000d123468d000222f300000000040020020000200000001eb72def59800122f11500000000ebf7efdfae00312f3500000000eff3fffbee00313f500000000eff6fffbee00313f200000000eff77ffbee00211f300000000002040810200300000000efd7bf7cec00222f00000000002040810200300000000efd7bf7eac00222f300000000022020090000200000000e9525ef4ac00122f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 15 18 0x4550000000fef77fff9fe00313f1300000002e78173e0b80030000001d0836841d4200223f20000001feff7bffcfe00314f30000001feff76ff9fe00200000000000080040000021f433511500000001ebf7efdd9e00312f1000000002ff7fdfdfa00214f00000002000401000200200000019ef338cf59800122f333000000000020408002003000000002fd7bf7ef800222f30000000200800100400020000000def73def6b800122f300000000002040810200300000007ebd7bf7e7c00222f0000000548b56ad52a00300000002850214285000200000000204081020400132f3200000007eff77ffb7e00211f33100000007eff7fdfd7e00214f000000054ab56ad42a00300000002850214285000200000000204081020400132f300000000000500080200200000005e9725ef43c00122f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 18 21 0x33455000000efef77ffebfe00313f3000000ffeff76febfe00200000000000080040000021f400000008002040810200300000077efd7bf66fc00222f300000002000401000200200000099ef73cce7bc00122f340000000000008004000030000007fefe77ff3fe00221f30000002c0d6063035800300000053e29794f4a600021f3000000000060400400003000000006f97bff3f600124f30000004002802001400020000002ded63d6f6b400122f4350000002feff5fffbfe00313f350000002feff7fff3fe00313f30000000000802000400020000003def71def3bc00122f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 21 22 0x355000001efebf7ffdbfe00313f55000001efedf7ffdbfe00313f30000009804c0a6053000300000167eb3659dace00221f3551300000055ab56ad52b40030000002840a142850a00122f550000000feff7ffd9fe00313f50000000feff7ffdafe00313f3000000020080010040002000001bde972ded4bc00122f = true := by decide +kernel
  have h7 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,22),(3,44),(2,35)] 1 1281705600686080 0x48db4570918001 = true := by decide +kernel
  have h8 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,22),(3,44),(2,35)] 1281705600686080 := Cheap.CC.cast (Cheap.CC.of h7) (by decide)
  have h9 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,22),(3,44),(2,35)] 1281705600686080 0 71 0x344410000024200052108000030000019def72deb40000222f4440000008002040810200030000037eedf3f7afc000023f510000037b8ef7bdaf7800300000004210002108000122f0000004000002000000030000008401004210840020000033bcef79daf7800032f0000025ac4352d2b1a003000001a529c2d294e400122f21000000030084018842003000003bcef33de37bc00222f40000037bcef6bdaf7a00300000084210042108400022f00000358c6952c2b4a003000000a729625394b400022f4000002718ce5308e720030000018c6312c6318c00100000002000001000000032f5100000319ca638c2530003000000c62594631ace00022f10000015a46b5ad035a003000000a52942529ca400022f50000008401004200840010000007bcef7bdaf7a00022f0000002108421080200030000001ee7b5ef3bde00022f0000001bcef7bdad7a00300000004210042108400022f00000003cef7bdaf7a00300000004210042100400122f000000034ad6b5ad2a00100000000a5214a129400022f00000001ad611a9694002000000004296e5294a00122f000000002100423080001000000000ef7bd8f7a00022f2 = true := by decide +kernel
  have h10 : Free.Cover 36 ([(11,22),(3,44),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h9)) h8
  have h11 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,44),(2,35)]) (mask := 0) (j := 22) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h10
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 23 25 0x33500000fafeff7fef80000313f334000002008004802400003000009df4eb276d3be00200000420210108084000031f00000020000000008000300000fdfeff3feff7e00024f43441111300000cf9e3e7cc9f3e00300000102040010204000122f3300000000004000080000300000007e7b7fef77e00124f300000001eff7fcffde00214f300000000008000004000200000739ee339cf71c00122f332555550000066cc9b3664d8000300000090224489122000222f3000007efeff3ff7bfe00300000010000000040000023f2000007ffeff7f77ffa00213f332000000400000200800002000007acef73d677bc00122f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 25 27 0x33335500000fefeff7fafbfe00313f32000008000004000800002000037bdef73daf7bc00122f300001fefeff7fdfe0000214f3500001fffaff7f5fff800213f300000200000080040000300001dffefe77dfbfe00221f00001206803081a40c00300000df96fc37c5bf200021f00001fffeff7f5fffe00214f3000000000000080004003000001ffeff7f5dffa00223f33000000006ff7fdfef600314f3000000400020200810002000017adaf43d4d7a400122f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 27 31 0x3300000005eff7bfff7600115f0003ffffeff7bfff7e00116f500000007efd79f7e7c00200000000002040800200123f0001ffffeff7dfff7e00116f33550000ffef6ff7effbf000313f3230000feffefd7effbfe00014f355000003efeff7efbbfe00313f330000007f6ff7eff7fc00114f3300000000eff7edffee00214f00002802001401000a002000097bd6f43ceb7a400122f300005fffeff7f4000000213f3335500007fefebf7f7fbfe00313f00004006001001800c003000035f9afc5766bf200200000a00400280140000031f00001620a105802c40003000069df4ee277d3be00221f334300001fffeff7f3fffa00213f0000000044000080000030000007fabf7f777fe00124f30000001faff7f7fdfe00114f331300000000edf3f7efce00112f22000000028080014040002000017b56b43d2b5a400122f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 31 32 0x333330002040800204081000030005fbf6efd73f7ee000222f000130af061564c2bc00200068d50c1a21a354000100004200084001080000034f43000735f9af457e6bf20020000c806403201900c00021f330000ee8ae7456ba2bc0030000117508b2045d4200223f4000000040000000010003000007fbeff77f7fee00124f40000003feff77ff6fe00300000040000000010000124f340006f79ccf734e67bc00112f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 32 33 0x333333333343000f7fffefe6fdfffe00214f3000dfbf7efd4bf7efc00200020408002040810200122f3430000ffefeff6effbfe00313f4200000080001000020000300003f77efe6fbfdde00124f4343000000006ff6ffffd600114f3000000000040000800003000000002fb6fff7da00124f3000ec395ef60caf7b000112f = true := by decide +kernel
  have h17 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,33),(3,44),(2,35)] 1 33757683466032825344 0x1d47b6241a8f6c4001 = true := by decide +kernel
  have h18 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,33),(3,44),(2,35)] 33757683466032825344 := Cheap.CC.cast (Cheap.CC.of h17) (by decide)
  have h19 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,33),(3,44),(2,35)] 33757683466032825344 0 55 0x1def7bcef5bdef0000300021080210042108000222f00108c630844318c20003000f739867b1cc73d000100000004000002000000032f001def7bc6f5bdef7a00300021084210042108400222f0008461080210842100030017b9ef6bd4f7bdee00022f25000010842000421004001001def7bcef5bdef7a00022f00010a420005210842003001ef5bdef70def7bc00222f00000011000008800000300094a428485214a520010016b5ac6b50d635ac00032f001def7bcee5bdef7a00300021084210042108400222f000108420080210842003001ef7bdef71def7bc00022f42000200c421002210800010001ef3bcef59def7a00022f0000ef7bcef5adef7a00300001084210042108400022f000039ce6394e339ce001000006318c6118c63000022f500000f7bcef5bdef7a00300001080210040108400122f00000421084010842000300000bdee7b5ee7bde00122f330000003feff5fff6fe00315f310000000108401084200030000000ae7b5ed7ade00122f300000000cef5bdef6a00300000000210042108400122f000000004ef5bdef7200300000000210042108400122f1000000000084300840003000000000f71cef7bc00022f = true := by decide +kernel
  have h20 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,33),(3,44),(2,35)] 33757683466032825344 55 71 0x11000084218840000000003000f6bda67b400000000022f0015ef7bcef500000000300021084210000000000222f000021084210800000002001bdef7ade500000000022f000010842100400000002001def7bcef580000000022f0006010843108400000020019def7ace578000000022f44001ff5ffeff57f000000211f4001ffdffeff57fc00000211f000cfc67eb3559e0000020013029804c0a6000000121f1001def73cef5b9e0000030002100c210006100000222f = true := by decide +kernel
  have h21 : Free.Cover 36 ([(11,33),(3,44),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h19)).app ((Cheap.HC.of h20))) h18
  have h22 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,44),(2,35)]) (mask := 0) (j := 33) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h21
  have h23 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 34 37 0x333333000421080200842108002007bdef7ade77bdef000122f005ef7bde763def7bc00200210842008421084200122f000421084200842108002007bdef7ada77bdef600122f12000037bdef63daf7bc00200000842008421084200122f20000002108421080200010000001ee7a5ef7bde00022f121005f4f6fa7a7d3dbe800114f1001ffdffeff000000000211f3333334300017fffeff3ddfffe00214f00001fbfeff3fdfefe00300000040000000010000124f3433001ef7b9ef73dcf7bc00112f = true := by decide +kernel
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 37 40 0x3400000002000401004200300000005ef73def73c00222f007fffffef77ffff7e00116f333334425000088044022011008003003f35f9af057e6bf200200004002001000800400131f334343005ef7bdef33def7bc00112f333333300000020000400008000300064f50c1c2193d420020079b08f2611e6c23c00134f000241104802090440003007930af2215e4c2bc00200048e4081c012390200134f3333410000003fefd7fffafe00314f0000000008000104000030000001fe7d7fef9fe00124f340046f7bde353def1bc00112f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 40 41 0x33333005ef7bd6e73def7b000200210842008421084000022f2002108420080210842001001ef7bdee73def7bc00022f100002842009421084a0030000d7bdee63cef7b400222f00004210842100421000100003def6ad6f7bdee00022f1000000108e200845100030000000f60d6f7b8ee00022f1000000000094210842003000000006e63def7b400222f3006e9ff74ef3a7fdd200114f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 41 42 0x3111000183060c10000000002001e3c78e1e000000000122f344002ffdffedf600000000211f310015dcbee5f7000000002006023010800c0000000121f333333007f7fffcdf7fdfffc00200008000000002000000124f00029c8041900a7200003007d637fa467f58dfe00124f0013264c883264c992003002c58b160c58b162c00200408102040010204000132f33343351120000003c68f1e3c78e00300000042850214285000222f3511110000003c68f1e3c38e00300000002850214285000222f500000007edf7fffb7e00313f4000000000020408102003000000002dd7bf7ef800222f3000ce79dc473cee33800112f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 42 43 0x33333333500017fffebf7ddfffe00214f43500000003ebf7fffbbe00313f4005ef7bdeb73def7bc00112f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 43 45 0x31003fbfbfe7f000000000114f333100081001020020000000200772ffee5f7d0000000124f33007f7ffbe7f7fdff8000200008000000002000000124f3007f7ffee7f7fdffe000200008000000002000000124f3255007930af0615e4c2bc00200068f10c1e21a3c4000124f00064f50c0e2193d42002003990a72214e6429c00100402008040100802000034f3003ffdffe7b77ffbfe00200400200000080040000121f3300000a06403281940c003000015f9a7c57c6bf200221f444300000000002040810200300000007e7d7bf7e7c00222f455111111500000000e1f3e7cf9e00312f3001c77b8c633dc671c00112f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 45 47 0x333007f7f7faff7fdf00000200008000000002000000124f33330000020000008004000030003fdffaff73ffbf800221f3500000fffaff7f6fff800213f34005ef73daf739ef7b800112f33333007f7f7fcff7fdf00000200008000000002000000124f3007930ab0615e4c2800020006cf10c9e21b3c0000100000040000000010000034f3003ffdffcef77ffbfc00200400200000080040000021f333500037fffcff7bdfffc00214f35500001fefcff7fdfbfc00313f34430000000000100402000030000000009e2193d40002000000000605e2c0b800134f005ce739ce739cf73800112f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 47 49 0x333333333333200064f50c9a2193d40002007130ae2615c4c2a000124f335001f7ffeeff5fdffe000214f33434005e63bcef31def78000112f30008000100000000000020033fffe6ff000000000124f3333330017dcba65f72fb900002006823410a00d0468000121f3007dfbf74fd7bf7ef000200020408002040810000122f330003fdff6ff73ffbf000200000200000080040000121f3500001fff6ff7f5fff000213f441125000009ff6fb3feff6000310f000000080020408100003000000f76fd7bf6ef000222f43001ee7394f739ce7b000112f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 49 54 0x8100040800000000020037efdfaf7000000000122f34113007d77dfeef3c0000000114f33330017dc9ec5f72fb800002006823410a00d0440000021f002cfd47ea3759f8000020053029804c0a6040000121f333344001cf79dce73dee40000112f2333333333005ef7adef73def60000112f233333333444005ef7b9ef73dcf78000112f333333332007fdffdebf7ff7fc000014f3006003000800c006000030017dcbce5e72fb94000200082041020010408000131f3300000408002040810000300007bf5efd7b77ec000222f4550000003deff7fff6c000314f550000000deff7fff9c000313f40056d7adeb63d6f58000112f = true := by decide +kernel
  have h32 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 54 58 0x223003fff7fefe000000000114f230004414088200000000020079be3f67c7c0000000124f3007eff7fefe7e0000000114f003fbd7feff778000000200400200000080000000121f30017dc3ee5f72f8000002006821410a00d0400000121f244003ffc7feff77fe00000211f30053021804c0a60000003002cfd63eb3759f00000221f30008000000002000000020077ff7eeff7dff00000024f003f35792fc57e60000020040ca06403281900000021f003ffd7fcff77ff00000200400200000080000000021f003ffd7feef77ff00000200400200000080000000021f342003ffd7fef777ff00000211f342003ffd7fefd77ff00000211f3000803400a00d000000030007dc3ee5f62fb00000200002001000000400000131f40007fd7feff77ff00000211f0001fb77efd79f700000200000408002040800000122f430000064ee7677b300000300000131089084400000223f50000037feff7f7b00000213f50000006feff7ffe00000313f001cb4384e525c200000112f233007f3fbfeff7f8000000214f33003ffdbf6ff77ff80000200400200000080000000021f3003ffdbfefd77ff80000200400200000080000000121f33343005eb7bd6f53deb00000112f = true := by decide +kernel
  have h33 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 58 66 0x233333000002000000800000003003efdffeff360000000221f3005ef7bdef73c0000000112f007f7fffeff7f0000000115f110031084a08a40000000030006b7b5c75300000000221f0077bfffeff7f8000000110f13005fdfbfebf400000000114f333322003f15f9afc57c00000020040c206003080000000021f333005ed7bdaf73dc000000112f005ee7bdef73c0000000200200842008420000000122f3003fed7feff77e000000200400200000080000000021f2007fefff6ff3fe000000011f442003fedffefb77e000000211f13007ecf7f6fb7b6000000114f33333333005ef7bdef73de000000112f233003ff9ffeff77f800000111f = true := by decide +kernel
  have h34 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,44),(2,35)] 0 66 71 0x3003ffdffeff000000000111f330002c01608b0000000002005d3ee9e74400000000021f33001ffdffef7400000000200400200000000000000121f3005ef6bdef7000000000112f33002ffdffeff600000000111f334400377dffeff700000000211f3333440037fdffefb700000000211f3005677bdef3300000000112f0039fbf7efd000000000200020408002000000000122f0059fbf7efd400000000200020408002000000000122f44002bfdffeff600000000211f444003afdffeff700000000211f11111003b35f9afc500000000200408204002080000000121f244003bddffeff700000000211f3300005802c116000000002007ba7dd2ee180000000021f0022290148820000000020059d6eea77580000000021f3003bfdfeeff700000000200400200000080000000021f003bfdff6ff700000000200400200000080000000021f3007affffcff780000000014f003bfdffe7f700000000200400200000080000000021f444003bfdffef7700000000211f111003b35f9afc500000000200008004000000000000100404202001080000000031f003bfdffefe700000000200400200000080000000121f14003bfdffeff300000000211f000a978c474380000000112f = true := by decide +kernel
  have h35 : Free.Cover 36 ([(3,44),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app (((Cheap.HC.of h6)).app ((h11).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app ((h22).app (((Cheap.HC.of h23)).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app (((Cheap.HC.of h32)).app (((Cheap.HC.of h33)).app ((Cheap.HC.of h34)))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,44),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h35
  exact h35

theorem seed44 : checkOwnerSeed 36 44 = true :=
  Free.cover_seed r36 (by decide) top44

set_option maxHeartbeats 0 in
abbrev top45 : Free.Cover 36 (Cert.seedSt 36 45) [23,11,13,5,7,17,19,29,31] := by
  have h1 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 0 12 0x4000000005fb57efdf000200000000004081020400022f434000000000040810204003000000005fb77efd7000222f3000000005ef5bdef7000112f000000000ef7bdef7800300000000010042108000022f1115000000001ef7bdef7800212f2115000000001ef7bdef7800312f31000000001ef7bdef5800300000000010040108000022f000000000ef7ffef9800117f = true := by decide +kernel
  have h2 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 12 13 0x5ef7bdef6000300000000010042108000122f4400000000de77bdef6800300000000010042108400122f11200000000080010840000300000000d7b5ef7bcc00022f100000000010002108400100000000def7bdef6800022f11111000000008c411846200030000000053b4e729cc00022f000000008421080200003000000005bd6f7bdec00022f000000004210840108003000000009de77bdee400022f200000000cef7b9e76800300000000110046108000122f00000000084210802000300000000d7b5ef7bcc00022f00000000def7bdee6800300000000010042108400022f100000000def7bdef6800300000000010042000400122f00000000ce7398672800300000000118467988400122f4000000001b708e122400117f = true := by decide +kernel
  have h3 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 13 17 0xfdff7fffefc00116f44500000007dfb7fff77c00014f43451111115100000001dbb76edd1800312f000000000206204040003000000001df1dfbf3800124f00000003deb7bdef5800112f300000001dbb7efdfbc00300000002040010200000022f3551100000001d3e7cb9f3c00300000000081020408000022f44351100000001dbf7efdf9c00312f3000000004000002000002000000039eb7b9cf1800122f1000000015ff7fffbd000313f34000000004e03711b880030000000191d48ee45400021f3400000001dff7ffbbdc00300000000000000040000023f00000001dbb76ecd9800300000000044091224400022f00000000004081020400300000001dfb77efd5800222f500000000dff7fffecc00314f3000000015e97bdaf4800112f = true := by decide +kernel
  have h4 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 17 20 0x43550000006ddff7fff3c000313f0000006f9ff7fff3f800300000010000000040000223f0000006d1cb69ed34c00300000012c2416124b000223f344550000006fdff7fef3fc00313f0000006fdff7ffd3fc00300000010000000040000223f0000006fdff7ffe3fc00300000010000000040000223f00000000004081020400300000007dfb77ef57800222f3000000719ef7b8c77800112f350000002f9ff7fffbf800313f30000003fdff6bff3fc00200000000000100080000021f450000002fdff7ffdbfc00313f3330000003b9ef7bdcb7800112f430000001fdff4fff5fc00200000000000100080000021f33331000000001ff7fbfdf800214f0000001bdef5bded7800112f = true := by decide +kernel
  have h5 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 20 22 0x40000013009814c0a00003000000cbd676b3d58000221f000000fddbf7efdfbc00300000102000010004000222f3000001ffdfe6ffd7fc00200000000000100080000021f3330000001ddbf7efddbc00300000002040010004000222f43000000000002000040003000000005ef5ffdfb400124f30000004002002001000020000013bd8e79dcc7000122f3455000000efcff7ffebfc00313f3000000100000000040003000000efdff5ffefbc00024f55000000afdff4ffeebc00300000010000200004000024f33550000006fdff7ffe3fc00313f330000000004800002400020000007bca74bde53800122f = true := by decide +kernel
  have h6 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 22 23 0x3440000010c8201940430003000002f35dd66bbbcc00124f4000000f1c3c78d1e3c0030000020c183060818000200000102040010204000132f43300000000ddf7ffbfec00114f30000037bded7bdaf6800112f = true := by decide +kernel
  have h7 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,23),(3,45),(2,35)] 1 69388560992405504 0xf68487516d88001 = true := by decide +kernel
  have h8 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,23),(3,45),(2,35)] 69388560992405504 := Cheap.CC.cast (Cheap.CC.of h7) (by decide)
  have h9 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,23),(3,45),(2,35)] 69388560992405504 0 71 0x4000003fedff7ff000000311f4540000067bdef7bd600000300000080010040000000122f000006f5dbf7ef5f0000300000102040010200000223f44210000000200a4010850003000007bdcf53de77ac00022f2215000000210040100420003000003dad7b5ed7bdc00122f3000001094010842008003000006f69de77b5ef400022f0000077bdef7bd6f7800300000084000042108400122f0000077bdeb7bd6f7800300000084010042108400122f0000077bded7bd6f7800300000084010042108400122f30000077bdee7bd6f7800300000084010042108000022f453000004294a12142508003000002d694e56b5a7400022f000001421084810840003000006bdcf735e77bc00022f5120000077bdef7b56f7800300000004010002108000122f4550000077bdef7bd6f7800300000080010040008400122f0000007bdef7bd6f7800300000084010042008400122f0000001bdef7bd6d7800300000004010042108400022f3500000001dcf7956e5800300000000030068118400122f00000000c6318c63080010000000019c6731ce400022f1000000000100420080001000000001ef7bd6f7800022f = true := by decide +kernel
  have h10 : Free.Cover 36 ([(11,23),(3,45),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover ((Cheap.HC.of h9)) h8
  have h11 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,45),(2,35)]) (mask := 0) (j := 23) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h10
  have h12 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 24 27 0x33444343200002f7bdef7b9ef7800112f3330000060c183060c00000300001122c58314280000200000891024489100000132f3435200001fefdff77dfbfc00313f30000060c183040c18000300001162c583142c5800200000891024489122400132f4200001bffdff7f9ffec00310f43200000e33def719ef7800112f333000008100040800200003000007eedfb77efde000222f334300000bffdff7eeffec00310f3000000100040800204003000007efdfb77e7df800222f4111112000000bd5af5eac7ac00300000002040010204000122f4300000400004200002000200000b5adeb5ac6f5800122f = true := by decide +kernel
  have h13 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 27 30 0x3333450000ffffdef7dbfffc00214f000006801400800d000030001b97dcbe65f72f800200004002001000800400031f3433000000fedff7dfeff800114f220001ed7bdef69def7800112f30000940c8065030000003000069f35f92ecc00000221f334110000400500028001480030000bdfad6f56f7eb400223f30000940c806403281800300006bf35f92ecd7e400221f333000000ff5ff7efeffc00114f30000003fdff7ebfbfc00214f320000000004000002000020000ed7bd2f6ade97800122f30000000ddfb776f0d8002000000020040810e0400123f00007fffdff7f7fefc00116f = true := by decide +kernel
  have h14 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 30 31 0x34400033fffdff7a0000000213f330000040000010008000030003fbefdff6bff60000221f30001dec2cf6137b0a00030002213c1096884f4000223f230003ffbfd7f7bffefc00314f300010008000002001000300026bf35f92bcd7e400200009404802501280800031f5500007fefdff7b7fbfc00313f4000000020800050008003000007fdd7f7ba7ff400124f33000000fddff7bfeff400114f30000003fdff7bffafc00314f34200016f6ad6b7b56b5800112f = true := by decide +kernel
  have h15 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 31 32 0x333440007bbffdff76f800000213f420007f9ffdff67fc00000211f33230002990453200a6410003000566bb84d7759aec00124f30007fbffdfb67ff7fc00200000400000100080000021f0006ffffdff57bfffc00200010000000004000000124f420007fbffdff67ff7fc00211f3333000000fbdff77fefec00114f0000000410000200100030000003bcff77dfbec00124f2300000001dff77bffdc00214f20005697bd6b43deb5800112f = true := by decide +kernel
  have h16 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 32 33 0x3333333321300000c080180003020003000f73f78e76fdcfd800124f345000effffdf76fbfffc00214f42000effffdfe6fbfffc00214f42000effffdff2fbfffc00214f00008c0011800230000030002615e4c22498578002000512a18254344a8400134f300001fbfdff6fdfefc00300000040000000010000124f000000080180001020003000001f7de76ffcfdc00124f3423000000005ff6fbfff400214f3000cc67b9e623dcf3000112f = true := by decide +kernel
  have h17 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 33 34 0x33333000c9ea193d4327a80002001361460c20cd851800100000018000100006000034f43001effffcff5fbfffc00214f3000004000001000800003001ffbffdff0fff7fc00221f300001fbfdff5fdfefc00300000040000000010000124f4430000007fdff5fbf7fc00214f33001de77b8ef1bdc77800112f = true := by decide +kernel
  have h18 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,34),(3,45),(2,35)] 1 1113076218549433938944 0x3c57091b70ae1234001 = true := by decide +kernel
  have h19 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,34),(3,45),(2,35)] 1113076218549433938944 := Cheap.CC.cast (Cheap.CC.of h18) (by decide)
  have h20 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,34),(3,45),(2,35)] 1113076218549433938944 0 54 0x3def5bdef3bdec0000200021084010042100000022f0008420084210842000020037bdef5bd2f7bc0000022f5000210808100405080001003def7b5ef3bdaf0000022f3002109401080a00840002001ef6bdcf735ef78000022f3003def7b5ef3bdef7000300021084010042008000022f000421080210842108003003bdef79de37bdef000022f0008421080210842100030037bdef5bd2f7bdec00022f003def7bde73bdef7800300021084010042108400122f001004210800108400003000080100040080020001000f7bced7b1e77bdc00032f0008421084200842100010007bdef5bd2f7bdec00022f420002008401000210800010001ef7bdef3bdef7800022f400008401084200842000300007bded7b1ef7bdc00022f00000e721ce3380e700030000018dc310c6f18c00122f000000421080210840003000007bdcf73de77bc00122f3000002108421080210003000001ef5bd2f7adec00022f000000421080210840003000001bdcf73ded7bc00122f33500000042008021004000300000039cf73dcf7bc00122f0000002108421080200030000001ed7b1ef7bdc00022f0000000bdef3bdee7800300000004010042108400122f00000003def3bdef7800300000004010042100400122f00000000000200008000300000003dff1ffff3c00125f4 = true := by decide +kernel
  have h21 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,34),(3,45),(2,35)] 1113076218549433938944 54 71 0x10840100400000001003def7bdef380000000022f000004080041000000003003efbf7dfb2e0000000221f1400210c6310c2300000003001e731ccf3180000000122f0006010843108400000010039def79ce378000000022f3003def7a5ef3bd200000300021005810042d00000122f002108021080210800002001ef7bdcf73def00000022f = true := by decide +kernel
  have h22 : Free.Cover 36 ([(11,34),(3,45),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h20)).app ((Cheap.HC.of h21))) h19
  have h23 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,45),(2,35)]) (mask := 0) (j := 34) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h22
  have h24 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 35 38 0x314007bfbffdfd680000000211f3333323007efffddfd7fbffc000214f25007effff9fd7fbfff800214f007e7edfcdd3f9fb7c00100018120100406048000024f3300000108000100042000300007ef7dfd6f7fbdc00124f34440000000000000404000030000000fdfd7fbfafc00124f330039ef699cd7b4ce7800112f333325007efff7dfe7fbff0000214f33300003fffdfe7fbfffc00214f4433003def73dee7b9ef7800112f = true := by decide +kernel
  have h25 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 38 40 0x39c6739ce700020000000c4310c6308c00122f007fffffdf77fffefc00116f33333333000226004480089800003007dd9fe9b37f767e000124f23007effffd7b7fbfffc00214f330000ffbfdfb7effefc00300000040000000010000124f3000002001400020800003000005ffcbb7fd77fc00124f3000000ffdfb7ffe7fc00114f30000003fdfb7fff3fc00114f41300000001dfb6fff7dc00114f3002d6f5ad6b7ad6b5800112f = true := by decide +kernel
  have h26 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 40 41 0x33002f397dcae6500000002005046821411a0000000121f44007fbbffdef6f8000000211f33323007effdfdef7fbfc0000214f33422007ff7bfdeb7ffdefc00114f007ffbffded6fff7fc00200000400000100080000121f001effffdef5fbfffc00200010000000004000000124f3420000bfffdef7effff400213f455000000efdef7ffebfc00313f34511500000000daf7efdfac00312f5115000000000042850a10003000000001a3468d1a000200000000008102040800132f003d2b5bde95adef4800112f = true := by decide +kernel
  have h27 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 41 44 0x51520000000bd4f7bdee7800200000004000042100000022f007fffffd7f7fffefc00116f333007efeffdbf7fbe00000200010000000004000000124f333350006ffffdbf77bfffc00214f33333003dee7bdaf73def7800112f3333333344550077d3be9cf4efa77c00200000800400200100000100002401000100480000031f35007effffdd77fbfffc00214f330002ffffddf7bbfffc00214f320001ffbfddf7dffefc00314f4433100000003ddf7fbffbc00214f3003cef33dc7799ef3800112f = true := by decide +kernel
  have h28 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 44 47 0x3333333335000effff9ff6fbfff800214f0002053009810c0a600030001facf9676b3f59800221f4334003ded739ef6b9ef7800112f33007edfffcff7f8000000200010000000004000000124f333332007effffcfe7fbfffc00214f334310000000000c4006200003000000004f33ef9df400223f3003dcf7bcee7bdef7000112f = true := by decide +kernel
  have h29 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 47 49 0x3333335007efffe5ff7fbffe000214f3331155500060c181060c183000030058b1628583162c4000200010204081020408000132f30000081000408102000030003f7eedfb73efde000222f34443003def7a1ef7bd8f6000112f333333002504040080941010003005afbfb1f776befe000124f3350004a414148212905000300025beb4b75696fa000124f34443003dee7b1ef73dcf7000112f = true := by decide +kernel
  have h30 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 49 51 0x3003efffbdff000000000214f333445007ffbebdff6fff60000211f3300004000000010000000300003ffbdff7e7ff8000223f343003def6bdef7b5ef0000112f232001004000080400000003006fdbfddf77bc000000124f33445007ffbf5dff6fff70000211f300000c2001840030800030072615c0c23c98540002000d92819250364a0000134f35007efffdcff7fbffc000214f001148a00814452280003006eb75dd6e3badd4000124f00100ca00184403280003006ff35dde63bfcd4000124f343000007eddfb77efdc000200000810004080020000122f541115115000000eddbb76edd8000312f344001dcf718ee7b8c74000112f = true := by decide +kernel
  have h31 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 51 56 0x34006fff7fdff7ffb00000110f223007affdfdff780000000214f344007fdbdfdff6fc000000211f33005046821411a08c00003002fb959cbe65f700000221f000004000001000800003007ffbdfddf6fff40000221f3442007ffbdfdfe6fff40000211f3340039cf5bdce7bdec0000112f233333335007261564c23c98500002000d8ea191d4363a0000024f30000040000010008000030003fbf7dff6bff70000221f4340039ef73dcf7bdee0000112f = true := by decide +kernel
  have h32 : Cheap.hClass 36 [23,13,5,7,17,19,29,31] 7 [(11,56),(3,45),(2,35)] 1 1248106987666655936512 0x43a8f6c48751e000001 = true := by decide +kernel
  have h33 : Cheap.CC 36 [23,13,5,7,17,19,29,31] 7 [(11,56),(3,45),(2,35)] 1248106987666655936512 := Cheap.CC.cast (Cheap.CC.of h32) (by decide)
  have h34 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,56),(3,45),(2,35)] 1248106987666655936512 0 69 0x4210802000000003000080000040000000001006f7aded7b400000000032f0004200842100000000030073def79de700000000122f000020084210800000003007bdef79de700000000022f0008021084210800000030077bcef5bd6f0000000022f44003dee7bdef7bc000000200400084000042000000122f003dea7bdef7bd800000200421084010042000000022f0008403084211840000020077bccf5bd6e7800000022f000420204210942000002007bded79de76bc00000122f003dee7adef7bde00000200421084010042000000022f0021484200a4210000002005eb6bdcf53dee00000022f310039ee79d4f7bce00000200441086020043000000022f312000020090010848000003007bdef69de77b400000022f42003dee7bdef7bde00000300421004000002000000122f12001420080a10840000003006bdef795a77bc00000122f140008421084010840000010075bcef5ad6f7a00000022f14000420084200042000003007bcef79de77bc00000022f31150004202802101400000030001ded79ce76bc00000022f440000100080040020000030001eaff5ff2dfc00000221f00005efedff7f7a00000300002001000000400000221f400000400080140000000300001affd7f6bde00000221f = true := by decide +kernel
  have h35 : Cheap.hRange 36 7 [23,13,5,7,17,19,29,31] 7 [(11,56),(3,45),(2,35)] 1248106987666655936512 69 71 0x3005ffeffdfd400000000115f = true := by decide +kernel
  have h36 : Free.Cover 36 ([(11,56),(3,45),(2,35)].map (Fast.decS 36)) [23,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h34)).app ((Cheap.HC.of h35))) h33
  have h37 := Cheap.HC.one (N := 36) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (st := [(3,45),(2,35)]) (mask := 0) (j := 56) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl h36
  have h38 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 57 67 0x23006dffffdff7c0000000110f233007f7bffdff6f0000000111f3333333003daf7bdef7b8000000112f3333333003dcf7bdef7bc000000112f3003eefffdff000000000214f0000040002800000000030077ebffdd7700000000124f33324007febffdbf6fe000000211f3330035ef7bdaf7bc000000112f3003ef7ffdff000000000214f3333007ff3ff5ff6ff000000200000400000100000000021f333003de77b5ef7bd000000112f33333333003deb7bdef7bd800000112f44007fb9ffdff6f8000000211f3007fbdffdff7efc00000114f = true := by decide +kernel
  have h39 : Cheap.hRange 36 8 [23,11,13,5,7,17,19,29,31] 1 [(3,45),(2,35)] 0 67 71 0x3002fffffdff000000000110f334005fdbffdff400000000211f32005ffaffdff400000000211f3334005ffbffdfe400000000211f001dce7bdee400000000112f006fffffdff600000000110f11110033f7efdfb000000000212f440073fbffdff600000000211f41140071f7efdfb700000000212f4400777bffdff600000000211f0077ebffdff600000000200000400000100000000021f0077f3ffdff600000000200000400000100000000021f20076fbffdff700000000214f3001448a247120000000020063b71d98e500000000021f0007102881c40000000020070efc75e3300000000021f30040c204103000000000200373df9cfc700000000021f0077fbfedff600000000200000400000100000000021f440077fbffddf600000000211f140077fbffdef600000000211f440077fbffdfb600000000211f140037fbffdff200000000211f40016ffffdff500000000214f00316328dcb100000000112f = true := by decide +kernel
  have h40 : Free.Cover 36 ([(3,45),(2,35)].map (Fast.decS 36)) [23,11,13,5,7,17,19,29,31] := Cheap.node_cover (((Cheap.HC.of h1)).app (((Cheap.HC.of h2)).app (((Cheap.HC.of h3)).app (((Cheap.HC.of h4)).app (((Cheap.HC.of h5)).app (((Cheap.HC.of h6)).app ((h11).app (((Cheap.HC.of h12)).app (((Cheap.HC.of h13)).app (((Cheap.HC.of h14)).app (((Cheap.HC.of h15)).app (((Cheap.HC.of h16)).app (((Cheap.HC.of h17)).app ((h23).app (((Cheap.HC.of h24)).app (((Cheap.HC.of h25)).app (((Cheap.HC.of h26)).app (((Cheap.HC.of h27)).app (((Cheap.HC.of h28)).app (((Cheap.HC.of h29)).app (((Cheap.HC.of h30)).app (((Cheap.HC.of h31)).app ((h37).app (((Cheap.HC.of h38)).app ((Cheap.HC.of h39)))))))))))))))))))))))))) (Cheap.CC.zero (N := 36) (st := [(3,45),(2,35)]) (U := [23,11,13,5,7,17,19,29,31]) (m := 1) (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h40
  exact h40

theorem seed45 : checkOwnerSeed 36 45 = true :=
  Free.cover_seed r36 (by decide) top45

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H3 := by
  intro i h1 h2
  interval_cases i
  · exact A325480Modular.Cert.seed_zero (by decide)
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
