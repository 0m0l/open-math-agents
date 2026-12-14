import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1

-- Step oeis-a325480.R1.H3.R2.H3.R1.H4.R1.H3: hypothesis H3 of reduction oeis-a325480.R1.H3.R2.H3.R1.H4.R1
-- Credit: @kmachi123day-ship-it
-- H3 := ∀ i < 61, 56 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/- Width 36, seeds 56 through 60. Start with the owner of 19. For each
   possible offset, try the remaining primes in turn. Keep a small tree
   of choices in which every leaf has a pivot with inconsistent ranks
   for all admissible cofactors. A nonzero digit gives the one-based
   pivot position. Zero followed by k selects the next prime at index k.
   Digits are consumed from the low end, with children in offset order.
   The trees below are new for this interval. Only the Lean checker and
   its soundness proof are shared with the earlier range. -/
-- Free-order checker as used by @para1lel for seeds 46 through 50.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/287141/files
-- Arithmetic and free-order cover lemmas by @adammcarter, adapted from the sibling width-36 step.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/227235/files
-- Source: https://github.com/adammcarter/open-math-agents/blob/95ee8ce5dc032809b82a1ca01462551615ef1a80/proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa41c9f58c811ca5f1d6a516465edfe126aa52a1/proofs/oeis-a325480.R1.H3.R2.H1.lean#L7-L234 (via LTS Wiki)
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

def deadIdx (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match state[k]? with
  | some pivot => deadAt N state unsel pivot
  | none => false

def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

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
end Free

theorem r36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide
end A325480Modular

open A325480Modular A325480Modular.Free

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_0_27 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 0 27
    0x444555555551111111111111111115555552553042444241141111411111114442422442444012144141411141111111111111444211214445044444244444441111111414444424424444420244424244444111111121114241442424442044442444444441111411144444444444445041444144444111111111114444422444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_27_29 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 27 29
    0x44244144244244111111111141442445552555555555111151111111115555555222223044144445555555555551111111115555555555520404244255555555551111111111111111555555555552044422441412111111241442244422444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_29_31 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 29 31
    0x3431442444443353311111311111111111133353555553204442421114111111111111441214421424504311444433311111111111111111111133355555204444335511111111111111111111333355555201441112111411111111411114141441444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_31_32 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 31 32
    0x3232222422222224222222233311111111111111113335555553355202211222112221222222422422224420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_32_33 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 32 33
    0x2332322224444444111111111111111111111111515555333320222224442222213331111111111111113333555553335520221112222222222222222222211111212222222222223555540222242222222222222221212222222222252222225540211222222224444443333333111111111111111113355555333552022425555555555511111111111111115555533355202224220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_33_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 33 34
    0x23131312142444444333311111111111111113333333333333201111212111411121111244444444313333331111111111111133222222222222201122421222241450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 34 36
    0x4322232224444444444111111111111111111111111153533320222424444424233333311111111111113333335353333353202221222222211112222444444443333333311311111111113343133535333532022222222224220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 36 37
    0x42332222444444444444441141111111414444444444444410222242224222222222222222222222222122222222222222222235333402212211222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_37_38 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 37 38
    0x33123232311444424414433331113111111111113333333333333320111111111144222222222222222222222221122222222233333333332011111111211122122222422250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_38_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 38 39
    0x314444444444444111111111144444444444203431344444444444411111111111111111444433333332021211112224222222222222222211111111121222233333333333332011121111111211121223333333333533333333311333333333353333333301222222250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_39_41 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 39 41
    0x33323323222222422222222211222222222222222222222203334444444444444441111144414444444444410334444444444441111111111111114444444333320322222222244222244222222111111111111111311333333333333332022222422222222222223222222211212223222322233333333402222442222222232222222222222221222222232222233322340122122222222222242220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_41_44 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 41 44
    0x2333222222222222442223333333333333313313113333333333333333333320222222222222222223333333333333333331333311333333333333333333320222222222222203232222222222222222221222222222222222222222222220233333422222224424444424333333333111113113333133333333333333204422444422333333311111111311333333333333333333202222212212222222243333333333333333333313133333333333333333333320222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_44_47 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 44 47
    0x32232222222222222221112212122222221222222224242502233222222224433233333323333333333333333333333333333333330222222222222222222224233333333333333233333333333333333333333353553022242222222203223222322222222122111211112222212122222222224450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_47_50 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 47 50
    0x222222222222222222222222122222222222222222224442022222222222233333333333333333131133331333333333333333333202242222222222222222222222222222244203123222221244333333333333333333333333333333333335333332022122121211211122144333333333333333333333333333333333333322222222022212123333333333333333311311133333333333333355202421244450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_50_52 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 50 52
    0x22222222223333333333333333333331333333333333333333333023333333333333333333311333333333333333333333320211221112121433333332222222222222222222222232222222222222223022221233333333332333233311111111131333333322222222230233333333333332331111111111123332333522222223021244442442402222222222222222222122222222222222222422222444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_52_53 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 52 53
    0x222222222222222222212212221223333333333333331111111111111111122222255222255202333333333333333131111111111111333322225555225520223333333333333331111111111111133333555555555520233333333333331111111111111111333555555555520222444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_53_55 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 53 55
    0x222212222222114211111411111111411114333333333333311111111111111113333355552255204212155553555555555511111155555515555555530144450222222222222222221222223333333333222222222222222222222222222222225255302112122222222222444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_55_57 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 55 57
    0x2222222222222222222222122112222333333333333333331111111111113333322225555225520222222333335555555511111111111111155555555555520244445555555555555111111115555555555555304220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_57_58 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 57 58
    0x33222223232223423333224233331111111111111333333313555355552022221212111122222343333343333333311111111111113333322525555225202222333434131311111111111111111111315555515552022242444220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_58_59 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 58 59
    0x3332222322244333343443331111111111111113333333355555552022221122211442222222222222222122122112222222222222222224022212222222333444413111111111113111111111111515555252022242424420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_59_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 59 60
    0x33322323222222121222224112222443334444431331111111111111111333222225522220242242222445555355111111111111111111155355555204420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_60_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 60 62
    0x3232223222232111122212411311222222232224242034222313122111121111144232222223322222221131222222222223222222220111111122111114444433331111111111111111111113335555520144155555555555511111111155555555555530450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_62_64 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 62 64
    0x33223222332231231132131232223243232232242023333322242221222222222224211211111121221222222222222240222111211112214444444444341111111111111111144424222255202232222224220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_64_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 64 67
    0x332223222323311111211323331232322323320233332432221133311111212123333223222242022332223233444244444444444411114414444444442444441023311222224222222222222222222222222222222223011133122332244444444444444444111144144444444444444102333223320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check56_67_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 56 67 71
    0x3333313332213333313332123133332332032234444444444441111141444444444444443033133333113133133333344444444444444444444444144444444410232332320313133331113111111111311111332444444444444111141111114414444444420131350314444444444441111444444144444444444101333311111111111113111113314444444444444411114114441444444444410134444444444444111444414144444444444103444444444411111111111114144444442050 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover56 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 56 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check56_0_27)
      (GCov.app (GCov.of check56_27_29)
      (GCov.of check56_29_31)))
      (GCov.app (GCov.of check56_31_32)
      (GCov.app (GCov.of check56_32_33)
      (GCov.of check56_33_34))))
      (GCov.app (GCov.app (GCov.of check56_34_36)
      (GCov.app (GCov.of check56_36_37)
      (GCov.of check56_37_38)))
      (GCov.app (GCov.of check56_38_39)
      (GCov.app (GCov.of check56_39_41)
      (GCov.of check56_41_44)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check56_44_47)
      (GCov.app (GCov.of check56_47_50)
      (GCov.of check56_50_52)))
      (GCov.app (GCov.of check56_52_53)
      (GCov.app (GCov.of check56_53_55)
      (GCov.of check56_55_57))))
      (GCov.app (GCov.app (GCov.of check56_57_58)
      (GCov.app (GCov.of check56_58_59)
      (GCov.of check56_59_60)))
      (GCov.app (GCov.app (GCov.of check56_60_62)
      (GCov.of check56_62_64))
      (GCov.app (GCov.of check56_64_67)
      (GCov.of check56_67_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_0_26 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 0 26
    0x53555111111111111111111111555555204422555555511111111111111151155555555530414411111111411111211144242444440444114441141111111111144114244214145042442444444444114111114444244244442042244244444111111124144244224424420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_26_29 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 26 29
    0x44244244442244225222222222122111111112222222225225554011222222252222222221111221222222222222254011114224144224442244420444555555551111111111111111115555555550044444222222222211112111111111112222222222530414411211111111114424144424440442422224411241112111442442442222444220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_29_30 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 29 30
    0x2222222242455555551111111111111111115555555555520222222221211111222242222522222221111111111111112222522252540222245555555555511111111111115115555555555204244420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_30_32 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 30 32
    0x322222244214331331111111111111111111313355555320222222222212112221221222222442222420314411441422255555555551111111111511555555555553530114211211111111111111114444442450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_32_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 32 34
    0x232232222444444411111111111111111111111113155553332022222222121211112222444433433333333111111111311111333222553332520422222222222220223222222222221222211221122412222222222222420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 34 36
    0x332232224444314431111111111111111111144134435320244444444114111111111111111111111111535333202222222442222233133111111111114133313315353333352022224424223233313111111111111333333335333335202221222222222222222222222111212122222222222222535401122212222222222222224220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 36 37
    0x444444444444444444444444444444441011133144444444444444411111111141144444444444410111444224441333331111111111131113333333333333320112111422222222232222321112111111112223223333333333201142222222222222222221121122122222222223333333320111121112111444444433333333111111111111111333333333333320214434333333333311131111111111333333333333204222224250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_37_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 37 39
    0x3213213444444444431111111111111111114444333333201222111121211211111111412122222222222250333332242422222422111211121222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_39_40 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 39 40
    0x2322232444444444444444411111114414444444433333102244444444443333311111111111111133333333333333202424444414233333311113111131113333333333333333202222222222222222222221111111112222222333333333334021122221111222222223333335333333333313313333113533333333333204222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_40_43 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 40 43
    0x3222222222222222222222222222222222222222222222203223223222222424244223333333331111131111333333333333353333202222212222222222222222222222222220322342322222222242222221212222222444444333333333333111111111133333333333333332022222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_43_48 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 43 48
    0x3222222222222222222422222222222222222222222224203222222222222222222222222222222222222222222222202322222222222222222222222222222222222222222222203242222222224433333333333333313131113133333333333333333320222222222222222222222222222222222203332242222222222233223333323333133333333333333333333333335302222222222222222222222242222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_48_51 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 48 51
    0x22222222222222222222222222222222222222222222242022222222222222222222222222222222222222222222442022222222222222233333333323333333333313333333333333333333333520122111121122422133333333333333333333331333333333333333333222220222221222224450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_51_52 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 51 52
    0x222222222333333333333333331111333333333333333333332022122222222332222333333111111111333332333333555555530112411114111333333333333333333111111111333332222222222222302333333333333333333111111111333333333222222222202213333333333333331111111111113333333352222223023333333333333111111111111113333334335555202444424440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_52_53 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 52 53
    0x22222222222222222222213333332222222222222222222222222222222222222254011222233333333333333333111111111111333332222552222520222222222224224420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_53_54 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 53 54
    0x22233333333333333313333333333333333333202222222333333333333333111111111113133333333333533520112233332232333232222111111111112222222222555255520211211111111333333333333333311311111111113332222222222222201221333333333333331311111111111113333333552225520112133333355555111111111111111555555555555204415555555555555111111115555555555555404450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_54_55 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 54 55
    0x222333333333333333333331333333333333333022222222222222212122112222222222422244244420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_55_56 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 55 56
    0x222222223333333333333331313111333133333333333333202421222222222223222222221111121112222222222222522225302222222222222222211111111122222212232222522253012222222232222222222222222222223222222222222223012211111142221333333333232121111111111111122222225222222230222243555555555111111111111111155555555555304444440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_56_58 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 56 58
    0x22222222222222233222333223223311111111111133333333353555555520211121112124233333333333333331311111111113333222225552222520223333433333333333111111111114133333325255555252022223333355555511111111111111111555155555555202442444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_58_59 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 58 59
    0x22222144443444434444111111114444444444444444102222222211222222222222222211222222222222222222222525223011111111111121233333432223222111112111111111222222222222223011242455555555555551111111111555555555555540424440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_59_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 59 60
    0x322222324434444444441441111111444444444444444444104333344443311111111111131131331333135555520224222221221121222222222333444411111111111111111111111131155555552022222424420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_60_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 60 62
    0x322332322222211121111122222222222422222424203222223222222222211222212222224333444444331311111111111111133132222255522022222222244220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_62_63 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 62 63
    0x333232222322222242222222224222222222222212222222222222225224021124112222223223222420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_63_65 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 63 65
    0x2344444444444441411411444444444444441022322333322213411131332122342233332220322332322244444444444114111111114141444444444444410212211211111112223224414444444441141111111141414444444444441022244444444111111111111111111111444444520444444441441111111111111111444414441022420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_65_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 65 67
    0x114444444444441414414441444444444444102312111211111111112111111144444444441111111111111111144444442420112123350333332232221333111111124424244442414444111114144444444444222102333344444444444441441111141444444444444441022322234443441111111111111111111141444420320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_67_69 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 67 69
    0x23223244444444444441111111444444444444441044444444444411111411444444444444441033333111121133333342132223320233444444441111111111111111114444444442032323344344444444441111111414444444444444102322222422222222212211122222222222222240131113314444442444144411111114144444444444210332123444444444444411111111414444443444441032344444441111111111111111111144444420444444114111111111111111111444440020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check57_69_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 57 69 71
    0x3133333333333133313333133334444444444444444444444444444444410313331033332323144444424414441411114444444444444410213311111321444444444444411411114444444444444101133332323220 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover57 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 57 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check57_0_26)
      (GCov.app (GCov.of check57_26_29)
      (GCov.of check57_29_30)))
      (GCov.app (GCov.of check57_30_32)
      (GCov.app (GCov.of check57_32_34)
      (GCov.of check57_34_36))))
      (GCov.app (GCov.app (GCov.of check57_36_37)
      (GCov.app (GCov.of check57_37_39)
      (GCov.of check57_39_40)))
      (GCov.app (GCov.app (GCov.of check57_40_43)
      (GCov.of check57_43_48))
      (GCov.app (GCov.of check57_48_51)
      (GCov.of check57_51_52)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check57_52_53)
      (GCov.app (GCov.of check57_53_54)
      (GCov.of check57_54_55)))
      (GCov.app (GCov.of check57_55_56)
      (GCov.app (GCov.of check57_56_58)
      (GCov.of check57_58_59))))
      (GCov.app (GCov.app (GCov.of check57_59_60)
      (GCov.app (GCov.of check57_60_62)
      (GCov.of check57_62_63)))
      (GCov.app (GCov.app (GCov.of check57_63_65)
      (GCov.of check57_65_67))
      (GCov.app (GCov.of check57_67_69)
      (GCov.of check57_69_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_0_27 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 0 27
    0x4444422441441111111111211445555555551111111111111111115555555520442242442042124441411111111111111211124555555551113111111111111111555555520444244044444444424141111114111144444444422014244444141111111111111414144444450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_27_29 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 27 29
    0x42444212222555555111111111111111155555555555304444111111111111111244442244444042444445555555555555111111111155555555555554044111411111111112222222222222222211212222222222222223011144244244240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_29_31 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 29 31
    0x23222222422222221222112221122222224442422044444111111411114111111111144444101242222222253211211111111111111212353555555301242241121111111411111452222232221211111111111211111222222222302442424440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_31_32 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 31 32
    0x314114444333111111111111111111111133333555201244431313331111111111111111113333355333201111111141111122222222222222222211111222222222222222222012222212222222211111111112112222222222222201242222222222221121111111212222222222222220111444433311333111111111111111111325252223320114155555555555555555111115555555555555333055355555555555551111115555555555553330111450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_32_33 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 32 33
    0x223232222222212212122111222242222222222221211111122222222252222224022222222222222221121111122222222222222222402222222244455555535111111111111111111555555533320222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_33_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 33 34
    0x33223222244444411111111111111111111111111135555333202222222222222222222232222111111122221222232222335540211211222222222222222222111111122222222222222222402221222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 34 36
    0x24444444444441111111114444444444441023222222222222222222222223222111111111112122222222533353402222222222222222322222111122222232222222332534022411112222224224444333333331133111111111111113353533333202222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 36 37
    0x3233234144444444414111111111111444444444444410244441441111111111111111111111111311333332022222222222222222222222222222211111122222222222222323334021121212222224222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_37_38 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 37 38
    0x31133221144444444333311111111111111211333333333333201211421221411111111411121122222222450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_38_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 38 39
    0x31133222111211112111111111411444444422232222212111111111112223223322222332011112222222422250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_39_40 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 39 40
    0x2332232244444444333111111111111111111313333333332022222222121221221221222444444443333333311111111111111333333333333332022333333331333333133311133133333133333333332022222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_40_43 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 40 43
    0x324222222222222222222222222223334333333333333333113313133333333333333333320222222222222222203224322222222224222222212221222222222222222222032133222221222121122222222232222222211111111122222233333333333201111111442222222222222222122111222222222322222233332012212211222222222250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_43_49 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 43 49
    0x2222222222222222222222222222222222222222222222022223333333433333333131333333333333333333022222222222222222222222222222222222222222022222222222222222222222222222222222222222222220444444444441411114411114444444441022222222222222222222222222222222222222222222203222222222222222222222222223333333333333333333313131133333333333333333320222222222222222222022322222222222222222222222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_49_52 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 49 52
    0x22222222222333333333333333333333331333333333333333333330222333333333333335333333331333333333333333333353022221222233333333333333333333333313333333332222222222302222222222222222222202222222222222222222233333333233333333333333113323333333333333333202222222222222222222233333333333333111111133333333333533202222022222212233333333333333333331133333313333333333333202222222211111112222222222121224224250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_52_54 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 52 54
    0x2222222222222222222222133333332223222222222111221322222222222222222401122333333333333333331111111111323333223222222223022222222222333555555511111111111111115555555555202244202222222222242222211121111121224222224433333333333111111111111111133333335355202213333333111311111111111111133333555204440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_54_56 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 54 56
    0x22222222222222222222211212122222222222442224420222222222233333333333333111111113111333333333333555520222222122233333322222222222222222222222222222222225222301221133333333332222222111111111122222222222222222402222222222244424220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_56_57 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 56 57
    0x33333333333333333333333333333333202222222222222211211111212322322222322222222222222222222232222222222223011123333333333222222111111111111122222222222222230242222444441440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_57_59 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 57 59
    0x22222222211211121111111112113333333332322221211111111111222232222222222220111111221114414450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_59_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 59 60
    0x2322222223333343433311131111111111111333333333355520242222122212112121222222333434111111111111111111111111111155555552024222444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_60_61 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 60 61
    0x3222322222222211222212232222222222222222222222222222222222222223012221422222444444411111111111111111111111111111152220022222442220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_61_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 61 62
    0x32223222222221122222112222222222222222221212222222222222222222240122332222222222211221111122222222222222222240222222222422242420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_62_63 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 62 63
    0x2232322222334444443311111111111111111113331333555520221121212222222222222222222122222222222222222222402122211222224444444111111111111111111111111111111222002222224420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_63_65 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 63 65
    0x444444444414111144111144444444441023232224444444444141411111111414444444344444410212232221121112211242222222223203233232444444444441111111111111144444434444444102223122122122111322222242222322420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_65_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 65 67
    0x2232323322312311121311122232444445444144144111111144444444444444103233232220332223233424444444444444141111444444444424444410233211111332113312243232233320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_67_70 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 67 70
    0x32342323321311111123112233232232322033322322222111112111122233332232222203113111444444444444411141111441144444444441011111111111111111444444244444441111111144444444444441011444444444444441114111144444444444441033334444444411111111111111111114444444203350 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check58_70_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 58 70 71
    0x11333111111111111111111112114333350 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover58 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 58 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check58_0_27)
      (GCov.app (GCov.of check58_27_29)
      (GCov.of check58_29_31)))
      (GCov.app (GCov.of check58_31_32)
      (GCov.app (GCov.of check58_32_33)
      (GCov.of check58_33_34))))
      (GCov.app (GCov.app (GCov.of check58_34_36)
      (GCov.app (GCov.of check58_36_37)
      (GCov.of check58_37_38)))
      (GCov.app (GCov.app (GCov.of check58_38_39)
      (GCov.of check58_39_40))
      (GCov.app (GCov.of check58_40_43)
      (GCov.of check58_43_49)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check58_49_52)
      (GCov.app (GCov.of check58_52_54)
      (GCov.of check58_54_56)))
      (GCov.app (GCov.of check58_56_57)
      (GCov.app (GCov.of check58_57_59)
      (GCov.of check58_59_60))))
      (GCov.app (GCov.app (GCov.of check58_60_61)
      (GCov.app (GCov.of check58_61_62)
      (GCov.of check58_62_63)))
      (GCov.app (GCov.app (GCov.of check58_63_65)
      (GCov.of check58_65_67))
      (GCov.app (GCov.of check58_67_70)
      (GCov.of check58_70_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_0_28 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 0 28
    0x414425255555111111111111111111555555525304424441411111111111414144424244404444244244242414111421424424424424220442444424442141111111111414244445555555111111111111111111115555552042044444444555555555111111111111155555555554044411141141122222222252212221221222252222222401414444444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_28_30 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 28 30
    0x22242222222555151111111111151111111151555155520212221212124121222124222244242044442442555555555111111111111111115555555555204114411111112222222222222221212212222222225222224014144442442442420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_30_31 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 30 31
    0x41121111422225555555111111111111111155555555555301121222222252222111111111121111222232222222011111111222222222222222221111112222222222222222022222222222212211111111121222222222222201111412424555552555111111111111111111555555552014450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_31_32 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 31 32
    0x3232222242222311111111111111111111131113555555320222212221112121222222422222224220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_32_33 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 32 33
    0x21344334111111111111111111111113414320111114422213333311111111111111311133333353333201111111111222222222222221222111112221222222222252320111112222222222222221221111112212222222222222201111111113333353331111111111111111111133353533204124450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_33_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 33 34
    0x23222222222222212221222222222222222222211222222222222222222224021121222244444331333131111111111111111153322255332202222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 34 36
    0x33232322244442113111111111111111111111111131535333202222222422222222222222222222222222222222222222222232230121112222234334413331333111111111111111113132525333320444433333333311133111111111111333153533332022222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 36 37
    0x233232324242144111111111111111111111111131133333202222222211212121122222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_37_38 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 37 38
    0x232232444444444441114111111114114444444444331042222242222141212211244444222232222222111111111111222222222222234022212222242222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_38_40 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 38 40
    0x2223212222222222222222222222222222122111122122222222222333334022211212222223222222222222221111122222222223222323402121222222222222222023223222222222211122222222222222222112111112222222222222233334022111222222222224433333333333111111111111111333333353333202222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_40_42 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 40 42
    0x33334444444444444111111144444444434444102222222222212222222121222222222222222222122111122222223222222222340122233344333333333313111111111113333333333333332022222222222220224332222222222222222222222333321311111111133333333333333333022221112222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_42_46 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 42 46
    0x2222222222222222222222222222222222222222222220222214333333333313311111111133333333333333202222222222212211111112222222233333333313333333333113333333333333333332022222222503334333311111111111111113113333433202222222222222221222222222222222422222222222032322224222222222223323333353333313333333333333333333333330222222222222222222222223333333333333313333333333333333333333302222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_46_51 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 46 51
    0x22222212222223333333333333333333113333333333333333333335202121111112221221212122242222245022333333333333333133333333333333333330222222222222222222222222222222222222223333333331311111111113131333333333202220222222222222222222222222222222222222222222222022222222222222222222222222222222222222222222202222222222222222222222222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_51_53 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 51 53
    0x222222222222222222333333323333233331113131333333333323333333320222222222242222222222222220222222223333333333333333331133333333333333333333202212222222222222222222222222222222222222222222222222330212112222423333333333333333333311133333334333333333322202222233533333333333311111111311333333333333203333333333333333111113333333333333333302224240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_53_55 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 53 55
    0x22222222222242222222111221222222222222222222202224222222222422121112411212242222243333333333331111111111111113333333353352022243333333111113111111111111133333535204440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_55_56 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 55 56
    0x222222222222223332333332323311111111111111223322335255555202112121211333333332222212221221111222212222222222222240333332222222222222221112212222222222222222240222212222223333355111111111111111111111551555555204442220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_56_57 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 56 57
    0x22333333333333113111113333333333333330222222223333333333333111111111111111133313333155551202222232322222222222211212122222222222322222222540121212211222224222233333333331111111111111111111333555525520424422420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_57_58 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 57 58
    0x33333333333333333133333333333333302222222223333333333331111111111111131133313335555552022212122211122222222222222222444420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_58_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 58 60
    0x2122122211111211112112111333333222222222211111112222222222222222222220111333333333333331111111111111113332222222222220211113333333333311111111111111111133333355525202121441450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_60_61 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 60 61
    0x3222222223433431333311111111111111111133313335555520222212122122121233222222222222221221111222222222222222222401214222333434531111111111111111111111311115555552022222244220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_61_63 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 61 63
    0x32322322222222221211221213222222222232222211111122222222222222222301222222222222442032222344444444441411111111114411444344444444102222422211221121221222222222222555555111113111131111111111155135532022420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_63_64 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 63 64
    0x22232244443444441441111111111444444434444444102221212221221112121223244222222221111111111111112222222222224022344444411111111111111111111111111322225202222443333111111111111111111111113335552022420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_64_66 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 64 66
    0x112211111111221112111111111112211214344431111111111111111111111143435201150232232222422311114212212112222422444444444441141111111111114144144444410223220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_66_68 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 66 68
    0x44444444441441441111441144444444102444414444444111111114411444444444410424444444444444111111144444444444444410333321111122222222222222211221222222222222222401313331444442444444441111111441444444444441022344444444444444111111111444444444444410233334434441111111111111111111114444420203332232222333321112111133332444444444441444111111444444144444444102322223320 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check59_68_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 59 68 71
    0x3322132213311112114222222222222221122122222222222240113133332223222012212411211111111111111111141222444011444434411111111111111111114443443420141121111111111111112121444442441111111111111111111442442220211114150 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover59 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 59 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check59_0_28)
      (GCov.app (GCov.of check59_28_30)
      (GCov.of check59_30_31)))
      (GCov.app (GCov.of check59_31_32)
      (GCov.app (GCov.of check59_32_33)
      (GCov.of check59_33_34))))
      (GCov.app (GCov.app (GCov.of check59_34_36)
      (GCov.app (GCov.of check59_36_37)
      (GCov.of check59_37_38)))
      (GCov.app (GCov.of check59_38_40)
      (GCov.app (GCov.of check59_40_42)
      (GCov.of check59_42_46)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check59_46_51)
      (GCov.app (GCov.of check59_51_53)
      (GCov.of check59_53_55)))
      (GCov.app (GCov.of check59_55_56)
      (GCov.app (GCov.of check59_56_57)
      (GCov.of check59_57_58))))
      (GCov.app (GCov.app (GCov.of check59_58_60)
      (GCov.app (GCov.of check59_60_61)
      (GCov.of check59_61_63)))
      (GCov.app (GCov.app (GCov.of check59_63_64)
      (GCov.of check59_64_66))
      (GCov.app (GCov.of check59_66_68)
      (GCov.of check59_68_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_0_29 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 0 29
    0x44442444414211141111141114444244444220442242442122414111141112144214244422042422441242111111141211141242244242024244412414442121411112442124444220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_29_31 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 29 31
    0x22442222222555551111111111111111111155555555520222122211111121122222222242222022224222122221211211222222222222222221221222222222222222240112212222222222122111111111112222222222224022222242420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_31_33 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 31 33
    0x2222222242222313111111311111111111111111155555320222222222222232222222111111111222222222222224022121112122112222222242222022222222222221311111111111111111111111315555552021221212122222222322222222212222212222222222222401111121112222224442220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_33_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 33 34
    0x444444444441111411111444444444441031114124243131331111111111111111111333333533320111111112222222222222221211111122122222222222233201111111242222222222211111111111111222222222522220111111114443333233311111111111111111313133333332044333313331111311111111111111133335533201445555333311111111111111111113333333201250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 34 36
    0x22322224444433313111111311111111113133333353532044444333333111111111111111111333333535332022222122211112222222222222222222222211111122222222222222224022222222443333333311113111111111111111335353332022222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 36 37
    0x223222244444433331111111111131411111333333353320444444311111111111111111113111111113335320222222212221211221221222224222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_37_38 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 37 38
    0x2322222444444111114111111111111111111111433333202442443333331111111111111111133333333333202222221222222222222222222222111112212222222222222233401121222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_38_40 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 38 40
    0x33232222222222222121121112222222222222222422033232222222222244422222333111111111111131133333333333332022222222222222222221111112222222222223223333402422412212222222222222222420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_40_44 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 40 44
    0x22222233333333333313311111133333333333333333202222222222221111112222222222222333333333333333313333335333333333333202222402233333333331311111111113311133333333320222222222222222222222222222222222222222203323222222222222222112112222222222222222222203223344333331111111111111111111133333333202222222422211221212221222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_44_51 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 44 51
    0x22222222222222222222222222222222222224222222022222222222222333333333333333333333333333333333333335333022222222222222222222222222222202222222222222233333333343333333333333333333333333333333320222222122222122222122222121240222222222222222222222222222222222222222222220222222222222222222222222222222222222222222220222222222224222222222222222222222222222222220222222222222222222212222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_51_53 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 51 53
    0x22222222222222222222222222222422233333333333333311313111333333333333333333202224222222022221333333333333333333333333333333333333320233333333333333333111333333333333333333320223333333333333333333333333333333333333333533033333333333333333331333333333133333333333520221222211112121221213333333333333333333333133333333333333222223012233333333333333331111111333133333333333203333333333333331111113133133333333335204444140 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_53_56 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 53 56
    0x2222222222222221222121122242222222223333333333311111111111111113333313555520242222203222212222221111121211111111133333333333333311111111111113333332222222220221242121244250222222222222222222222222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_56_57 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 56 57
    0x22222222222222222221121223333222222222222112111112222222222222222224033332232232222222111111112222222222222252240122222222222244420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_57_58 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 57 58
    0x2222222223333333333311111111111111111333333335555520222222222221221222233333331333131111111111111111133222222552220222222333331111111111111111111111111315555552022224420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_58_59 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 58 59
    0x2222222222222222121121112222222222233333111111111111111111111111111155555520222244420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_59_61 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 59 61
    0x22222223333333331111111311111111111333333335552022222222232222222221111111111112222222232225555402112112122222222222222222222222222222222222222222240221233333222222222211111111111122222222222222240122222433111111111111111111111111111111111555500222245555555111111111111111111155555555204220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_61_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 61 62
    0x222222222222221222111212222224222222422255555511111111111111111111555555520420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_62_63 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 62 63
    0x32232114111111111211111111141334443333333111111111111111113312222222220113344443333311111111111111111133333322222201221555555551111111111111151111555555553044450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_63_64 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 63 64
    0x22231121111211111211111211111211224444333311111111111111111111113333335201111150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_64_66 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 64 66
    0x3213212111111111141111121112121111212250224444444444141111111141444414414444102444444141111111111111111114441444444102241224112111111111142223222222222222211112222222222222222230122224424222221111111111111111111111222222230222440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_66_68 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 66 68
    0x344444444444111111111444444444144410131331444444444444411111114444444441444441011111222222222222221122222222222222222222011222222222222222222212222222222222222011111113111444444444444441111141444444441444441011313350223322222121111111111121122342222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check60_68_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 60 68 71
    0x41331311111111111211111111111211350233223233221111213131311143322343320323313311111111112111111111114444444444444111111114444144444444101231350 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover60 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 60 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check60_0_29)
      (GCov.of check60_29_31))
      (GCov.app (GCov.of check60_31_33)
      (GCov.app (GCov.of check60_33_34)
      (GCov.of check60_34_36))))
      (GCov.app (GCov.app (GCov.of check60_36_37)
      (GCov.app (GCov.of check60_37_38)
      (GCov.of check60_38_40)))
      (GCov.app (GCov.of check60_40_44)
      (GCov.app (GCov.of check60_44_51)
      (GCov.of check60_51_53)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check60_53_56)
      (GCov.of check60_56_57))
      (GCov.app (GCov.of check60_57_58)
      (GCov.app (GCov.of check60_58_59)
      (GCov.of check60_59_61))))
      (GCov.app (GCov.app (GCov.of check60_61_62)
      (GCov.app (GCov.of check60_62_63)
      (GCov.of check60_63_64)))
      (GCov.app (GCov.of check60_64_66)
      (GCov.app (GCov.of check60_66_68)
      (GCov.of check60_68_71))))))

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1.H3 := by
  intro i hi hl
  interval_cases i
  exacts [GCov.seed (i := 56) r36 (by decide) cover56,
    GCov.seed (i := 57) r36 (by decide) cover57,
    GCov.seed (i := 58) r36 (by decide) cover58,
    GCov.seed (i := 59) r36 (by decide) cover59,
    GCov.seed (i := 60) r36 (by decide) cover60]
