import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1

-- Step oeis-a325480.R1.H3.R2.H3.R1.H4.R1.H4: hypothesis H4 of reduction oeis-a325480.R1.H3.R2.H3.R1.H4.R1
-- Credit: @kmachi123day-ship-it
-- H4 := ∀ i < 71, 61 ≤ i → A325480Modular.checkOwnerSeed 36 i = true

/- Width 36, seeds 61 through 70. Start with the owner of 19. For each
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
theorem check61_0_30 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 0 30
    0x242222224112212121222121221122222442204444412222222111111111111111211122252222304111421411111141411222222222222221121111122222222222230414442424042244141114121111111111114441144444055555115511111111111111111555555304441111441111114111111112124444555551111111111111111111511555332040 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_30_32 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 30 32
    0x222222222222211111111111111111111111111155555202222212222111122222222222222221111112222222222222224022112222222422202222222222222222211111111111111111122522255540222211121111122212122222244420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_32_33 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 32 33
    0x22222222222221113131111111111111111111131555552022222221111112222121222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_33_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 33 34
    0x12242222211111111111111111111111222222302222222222222121111111111111112122222225533012212222222222221111112111111112222222522233011121111121421122242222444440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 34 36
    0x13211111122222222313311111111111111111133333333333201111111111111142222222222222222111111122222222222222222011111444433332333111111111111111111333222223220214433331333111111111111131111111333353320415555555555555511111111555555555533301150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_36_38 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 36 38
    0x23322444443331111111111111111111113313333320242222222222212111222222222222222222202322222244444111111111111111111111111111111113550022222222222222222221111111111111222222223233334012222122122212222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_38_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 38 39
    0x2322244444333111111111111111111111333333332044444111111111111111111111111111133333202222222221222222222222222222111111122222222232222233402112212214442222222222221111111111111222222222222240222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_39_41 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 39 41
    0x3322422222222222222121122121222222222222222033244434441111111111111111111111444333202222222222121222212222222224443433333333111111111111111113333333233320222222222420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_41_44 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 41 44
    0x233222222224222223323323333333313133333333333233333333302222232333333333331313333333333333333333330122412122222222224222333333333333333331111113333333333333340333333333333333333333333333353333333302333333333333333333333133333333333330222022222222222222222222212222222222222222222220323444444444111111111111111114444444441022222222222212222211222122222222222233333333333333333333333333333333530220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_44_51 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 44 51
    0x222222222222222222221122222222222222222222402222222222222222222222222222222222222222222022222222222222222222222222222222222222222220222224333333333333333111113333333333333333302222222222222221222222222222223333333333333333333113333333333333333402222220222222222222222222222222222222222222222222202232222222222222222221222222222222222222222022222222222222222222212222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_51_55 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 51 55
    0x2222222223333333333333333311131333333333333333333320222222222212222222222222222223353333511311111111111111333335333202220222222222222222222221222222222222222222242204222222222222221111111121222222212222222225042222222222222224221122222222222222333333333333133131111111133333333333332022222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_55_57 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 55 57
    0x22222222222222222212111333322222223222122111112123222222222222224022233343333233323111111111111113323222222222202222224233331333131111111111111111113331335552044222202223333333333333111111133333333333333320224212222211121223222222222222222222222122222222222222222301111211122223333333333333111131111111133333333332522202222244240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_57_58 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 57 58
    0x222233333333333333111111333333333333333330212323233333333111111111111113333333333335530223222223232211111111111111111222223222255330111222222222222222222212222222222222222222223022322222232222222221222212222222222222222302222222222222222222122222222222222222222330411111142121221222233332221111121111111111111112222255230424140 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_58_59 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 58 59
    0x222223333333333333111111131133333333333333201221222223232231111111111111111123233232525553011111122232222233222222221222211222222322222222301111111114333333222222221111211111111222222222222223021122333332222211111121111111111112222222222302233322221111111111111111111112222255530444440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_59_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 59 60
    0x2222133333333311111111111111131333333333332022222222222222221111111111111111122223232225553022111222222222222222222222222222222222222222253011112111113333332222222211111111111112222222222222230242333333322222111111111111121112222222222223023333322222111121111111111111222222222223033333222321111111111111111111222222222230242322222111111111111111111111122225553014240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_60_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 60 62
    0x22222222233333223333111111111311131113333333355555202222214222232222222222222222222222222222222222222223011112122222242222242420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_62_63 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 62 63
    0x223222222221222222222222222221111112222222222222222224012211411122222222242222222555551111111111111111111115555552020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_63_64 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 63 64
    0x2332223444433311111111111111111111133343335520222222222222222222112111111122212222222222222401222111211221112222222222420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_64_65 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 64 65
    0x444441111111111111111111114444442013221244343331111111111111111111131333333332011211111111111111121141121444433331111111111111111311111333333220114333333111111111111111111111133333204150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_65_66 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 65 66
    0x243222444441311111111111111111111133333333520212222111121111122242222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_66_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 66 67
    0x3322444444441141111111111114414414444444102222121322222422222222211111112222222222222244021111122213124444442411111141111111111111424242222044444444411411111111111144144444444410222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_67_68 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 67 68
    0x44444444441111111111444444444444101311444444111111411111111111111144444442012244422111111111111111111111422222420111111111111111112244222111111111111111111121222424220111444444441411111411111114444444444241014444444444111111111111114444414444410144444441441111111111114444441444441044344111111111111111111111111444420150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check61_68_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 61 68 71
    0x43232223231123132222222222222221222212222222222224011113342323222320332321123323132321124331322222222111111111111111211222222240323222232023444444444444111111114444444434444410233321121311131113111133444444444444411111111444444424444410233322220 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover61 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 61 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check61_0_30)
      (GCov.of check61_30_32))
      (GCov.app (GCov.of check61_32_33)
      (GCov.app (GCov.of check61_33_34)
      (GCov.of check61_34_36))))
      (GCov.app (GCov.app (GCov.of check61_36_38)
      (GCov.app (GCov.of check61_38_39)
      (GCov.of check61_39_41)))
      (GCov.app (GCov.of check61_41_44)
      (GCov.app (GCov.of check61_44_51)
      (GCov.of check61_51_55)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check61_55_57)
      (GCov.app (GCov.of check61_57_58)
      (GCov.of check61_58_59)))
      (GCov.app (GCov.of check61_59_60)
      (GCov.app (GCov.of check61_60_62)
      (GCov.of check61_62_63))))
      (GCov.app (GCov.app (GCov.of check61_63_64)
      (GCov.app (GCov.of check61_64_65)
      (GCov.of check61_65_66)))
      (GCov.app (GCov.of check61_66_67)
      (GCov.app (GCov.of check61_67_68)
      (GCov.of check61_68_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_0_29 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 0 29
    0x3355511111111111111111111155535520225555551111511111111111111115555352022221222221222212111111111112112222222402121111111112122222221222111111111111112222222240112555255511115111111111111111155525202253555511111315111111111111155535520222055315111111111111111111111513555201221111112111111111111111111222140 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_29_31 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 29 31
    0x25355111111111111111111111111533552022222525551111111111111111111111533555320222222222111111111111111111122222252402221211111111211212222222255355511111111111111111111155535202022222222222222212221111111111111112222222240122211121221122211222252222212111111111111222222222240222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_31_32 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 31 32
    0x2222222211222221121112222222222222222121122222222222222254021211221333333331111111111111111111111335555202225515551111111111111111111111155355202220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_32_33 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 32 33
    0x243331111111111111111111111111333320222222222221111111111111111111111111111515520121221211112122122222411111111111111111111111111111111122200222555555511111111111111111111115555552022220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_33_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 33 34
    0x2222222423333331111111111111111111133333555320223233333111111111111111111113333333552022222111111111111111111111111111115553202222222211211221212222224333333331111111111111111111113335355202222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 34 36
    0x3222222242222111111111111111111111111111111535320242222223331111111111111111111333333535320222222222222111111111111111222322222253402112222111112212222222221553555111111311111111111111155335320255535551111111111111111111155533320220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 36 37
    0x32222222222212122222222232222221212111121122222222222323401111111221222222222222221212111111221222222222222240222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_37_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 37 39
    0x232222444431111111111111111111111111111343332022222221222121122122212222222222222033222222222222222222222221111111111111112122222323333402122211122121221244443133313311111111111111111133323233332022222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_39_40 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 39 40
    0x33222224444333333111111111113111111133333333332022222112222222222222222222111111122122222222222334011112222222222222222222221122222222222222222240122144443122212211111111111111111222223333222012222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_40_42 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 40 42
    0x24444444444141111111114414444444441022222222222222222222222222222222122222222222222232333011111111112112222233333333333333133111111133333333333333320221222240322244343331111111111311111111113313331320222222222122222222222222222221221112222222223223222334021111222222222222222222111111122122222222222224022222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_42_45 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 42 45
    0x22222212222222222333333331333311111333333333333333333202121111123322332222323322211111333333333222233332011112212222222122250244444444444411111111144444444444410222222222222222222222222233222222211122221222222222233234021122222222222222222222022223333333333333331111113333333333333333022222222222221111112222222222222222240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_45_51 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 45 51
    0x222222222222122222212222222222222222222222022222222222222222222222222222222222222222202222222222222222222222222222222222222222220222222222122222222221222222222222222222222022233333333333333111111133333333333333202222222222221232332223333333333331133333333333333333332021122212221222222222224022222222222222222222223333233333233113333333323333323333302222223333333313331113311333333333333333202221222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_51_55 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 51 55
    0x22222222222222222222222222233333333332333333331133333333333323322223022222222222222022222222222122111211121122133333333333333333111111333333333333332222022122222222225022222333333333333333311113333333333333333340222222222222212222222122212222222222022233333333333333333333333333333333333302222222333333333333333333113333333333333233333330222222221222333333333333333333313333333333333232222230222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_55_57 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 55 57
    0x2222222222222222221112222122222222222333333311111111111111111111133333552022220222222222222223332333333333313131111111333333333333333202222112222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_57_58 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 57 58
    0x22222222222221223223222222222222111111122222222223222222401211221333222222222222211111112222222222222222240222233333333333331111111111111133333332222552022222233333333111111111111111111111333335520222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_58_59 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 58 59
    0x2222222222222122211112212212122223333333333131111111111111111333333332552023333311111111111111111111111111121155202222555151111111111111111141111155532020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_59_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 59 60
    0x222222333333333311111111111111111333331333332022222212222222222222122111111222222222222222222402122111122222222222333331111111111111111111111113311155522022222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_60_61 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 60 61
    0x2222222222221112121212222222222222222212111222222222222222222401221222222233333311111111111111111111111111111125520222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_61_63 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 61 63
    0x21223333333311111111111111111133333333332021233323233331111311111111111113333333333552021111111121111121113333322222211111121111111111222222222222201111113333333313111111111111111111333333355201111555151111111111111111111115535552050 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_63_65 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 63 65
    0x232222222221222111221112211222414111111111111111111111111111111112220024444333331111111111111111111133333325220222222202322222222222222111211212211222343411131111111111111111111111111122225202222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_65_66 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 65 66
    0x222444444411111111111111111114144444141022221211111111111112112222222222222222111112222222221222222301212121222212111111111111111111111111122223040 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_66_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 66 67
    0x222222221122222222222122111111111122112222222222402222222222222211211122222222222222223012222222222222221222222222222222222224021211111221444422211111111111111111111122222222202444212111111111111111111111122112212022443431311111111111111111111111331322202222111111111111111111111111111111110020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_67_68 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 67 68
    0x1144444111111111111111111111114444442011111111122222222221211111111111222222222224201111111111142222222221111111111111111222222222201111111444444441411111111111114144414444441011444441411111111111111144114444441050 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check62_68_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 62 68 71
    0x113313111111111112311313311111111502232233223111111133122222224222221111111111222222222224032444444444444111111111444414444444103131133222022222223222112222222222212212122122222221222222401212111112214422222111111111111111111122222222202122222220 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover62 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 62 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check62_0_29)
      (GCov.app (GCov.of check62_29_31)
      (GCov.of check62_31_32)))
      (GCov.app (GCov.of check62_32_33)
      (GCov.app (GCov.of check62_33_34)
      (GCov.of check62_34_36))))
      (GCov.app (GCov.app (GCov.of check62_36_37)
      (GCov.app (GCov.of check62_37_39)
      (GCov.of check62_39_40)))
      (GCov.app (GCov.of check62_40_42)
      (GCov.app (GCov.of check62_42_45)
      (GCov.of check62_45_51)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check62_51_55)
      (GCov.app (GCov.of check62_55_57)
      (GCov.of check62_57_58)))
      (GCov.app (GCov.of check62_58_59)
      (GCov.app (GCov.of check62_59_60)
      (GCov.of check62_60_61))))
      (GCov.app (GCov.app (GCov.of check62_61_63)
      (GCov.app (GCov.of check62_63_65)
      (GCov.of check62_65_66)))
      (GCov.app (GCov.of check62_66_67)
      (GCov.app (GCov.of check62_67_68)
      (GCov.of check62_68_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_0_31 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 0 31
    0x4141233331111111111111111111111353333520411121114111111122223222222222121111122222225222222011111144214445022222221422112121121111211121242442042442412214111111244111124444244220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_31_32 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 31 32
    0x2213333111111111111111111111111333552022222333311111111111111111131111333355202222222211111111111111111112222222540222222221111111111111111111222222554021221211112211122222222222221111111111122222222222404112222242420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_32_33 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 32 33
    0x222222222212211211112222322222222222122112222222222222254012222222222222221122122222222221222240212122222222212221111111111121122222222240222222222555555111111111111111111111555552020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_33_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 33 36
    0x2222222222222111111111111111111111111113131535202211221121221112112222222222222012433331111111111111111111111113333320111122222233311111111111111111111133333333201111111211111111111211411114450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 36 37
    0x4444444444411114141114444441444410434341111111111111111111111114444201434333111111111111111111131113333332011111141111111222222212212212221111112222222222322232201111141114121111133333333311111111111111111113333333203353333311111111111111111111333333204450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_37_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 37 39
    0x324224443333311111111111111111111133333333204444111111111111111111111111114113333320222221222222421222222222222211112222222222223222224024111211122222222222220222242222222212212111111212124222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_39_40 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 39 40
    0x2222244411111114113111111111111111113313332022422121122111111422222222232222222111111111222222222222240222212244433333333111111113111111111133333333320222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_40_42 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 40 42
    0x222431333311111111111111111111131333332022222222222221211211222222222333333333333313333111133333333333333333022222220322222242333333133311111111111111133333333333320222222121221112222222222223222222111222222222222222224022222443333233323111131111111111123332333332202222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_42_45 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 42 45
    0x2222222222222222111111112112222222222242502343333311111111113111311333333333202222223333333333131133331113133333333331333332022222232332233332333331113333333333233333333022222111222222222222222335333333333331333333333333333333330222022222433333333333133311111333333333333333330222222222222211122212222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_45_52 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 45 52
    0x22222222222222222211122222222222222222222022222222222222222222222222222222222222222022222222222222222222222222222222222222224022222222222222222222222222222223333333333333333333333333333333333333333022222222202222222221222221222111222222222222222222402222222222222222222121222222222222222222202222242212222333333333333333111111333333333333333320211211111111122124222222122250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_52_57 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 52 57
    0x22222222222222222211122224222222222224222022222222222222222211122222222222222223323333333333111111133133333333333304220212222222222211112111112222222222222222250222222222222222222122222222233333333333131111111111111333333323333320222222222222022222221222222222211111122222222223333333333333333111113333333333333333202224450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_57_59 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 57 59
    0x222212221221111112111112111112233333333333311111111111111133333332322220222142145022222212222211111211112113232222222222222222112222222222222222223022222122222433333311111111111111111111133353320440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_59_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 59 60
    0x22223333333333333111111131333333333333332022223333322111121111111111111122222212225302122111111111122222222222222222211122222222222222222230111124233333332221111111111111111111222222222230242233332221111121111111111111111222222530124440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_60_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 60 62
    0x22233333331111111111111131111333333333203333333311111111111111111133333333332022222121222121111221213333322223221111111111111112222222222224012222222222220222222222222222212112114222222222333331111111111111111111111111131115552022222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_62_64 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 62 64
    0x2223333333111111111111111111133333333320222222222221121114222222222222222222111222222222222222222402112124224222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_64_66 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 64 66
    0x22222222212111111111121212122444311111111111111111111111111132222220222222222032222242423333111111111111111111113333333355202222221222222222222222212222221222222221222222524011121211242222222222111111111111111122222222222402222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_66_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 66 67
    0x222222212122122121111112222114224443133111111111111111111111133333332044333311311111111111111141111133133204111111111111111111111111111111111002220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_67_68 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 67 68
    0x14114433311111111111111111111111333333320111111111111222522222222222111112222222322222222011222232222222221112112222222232222222011222222221211111111111112222222222222011111434333111111111111111113111113332222011434333111111111111111111111113333332011150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check63_68_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 63 68 71
    0x222233444444444411111111114444441444441013321122111111332324444444444411111111114444444444410223322202223221111121111121112222212322344431111111111111111111111114444202220222243221221212113121112422224222212211111111111122222222222402223222220 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover63 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 63 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check63_0_31)
      (GCov.of check63_31_32))
      (GCov.app (GCov.of check63_32_33)
      (GCov.of check63_33_36)))
      (GCov.app (GCov.app (GCov.of check63_36_37)
      (GCov.of check63_37_39))
      (GCov.app (GCov.of check63_39_40)
      (GCov.app (GCov.of check63_40_42)
      (GCov.of check63_42_45)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check63_45_52)
      (GCov.of check63_52_57))
      (GCov.app (GCov.of check63_57_59)
      (GCov.app (GCov.of check63_59_60)
      (GCov.of check63_60_62))))
      (GCov.app (GCov.app (GCov.of check63_62_64)
      (GCov.of check63_64_66))
      (GCov.app (GCov.of check63_66_67)
      (GCov.app (GCov.of check63_67_68)
      (GCov.of check63_68_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_0_31 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 0 31
    0x1441144111111111111111111112123335311111111111111111111113133532013335311111111111111111111111133332045022222222222221211111111111111211222222402422112121111112222222221111111111111111111112222220211222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_31_33 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 31 33
    0x22222224122222222222111111111111122222222222402222222222122111111111112122222222224011121111222222222222222222222222222222222222302122222222222220123333311113111111111111111113133333201111111111111111111111111412114150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_33_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 33 34
    0x222222222222222211111111111111111111122222552021222211222222222212222211221222221222222222402412222222322222222222222222222222222223011111222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 34 36
    0x4444411111111111111111111114444410224222222211211111111111112111112222222302122111122222223222222221111122222222223222223011111111111211122222422240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 36 37
    0x111244333311111111111111113111111333333320111411111111111111111211422222222211111111111111111112222222222011221122250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_37_38 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 37 38
    0x444441411111111111111111111444441011443331111111111111111111111113333332012433323311111111131111311111133323333201122111141112111122222222222222221111111222222232222222201121144433332333111111111111111111113322223320112113333333311111131111111111111333333204250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_38_40 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 38 40
    0x222343333111111111111111111111113333332021411111111111111111111111111111111333002222221122112112121211212222222222022222222222222211111122142122222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_40_43 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 40 43
    0x222222222222222222333333333311131111133133333333333332022111122222333332333333233331111333333323333232330222222222222202223333331111111111111111111111333333320224222222221121111222221222222222222022222222222212222222222222122111111112212222232222234024222222222222222222222222212222222222222301211222223222222222222211122222222222222224012222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_43_51 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 43 51
    0x2222222222222222222222222222222222222222022222222222222222222222222222222222222220222222222222222222222222222222222222222202242222242222221112111122222222222422224011222122222222221111111222222222122222250222242222242222211211111222222122122222402112222222221111111111111212221221222225022222222222222222222112222222223333333333313113311111313313333334333320222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_51_57 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 51 57
    0x2222233333333333333113111133313333333333332021222112111211112112112222222233333333333113111111113333333333332022502224222221222211111111111422222222122225022222222222222222112112222222222222222220222222222222122211111222222242222222222502222222222222222221112212222222422222224022222122222222222221222233333333333333333333333333333333333333202221222222212240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_57_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 57 60
    0x221222222222222222221111111111111111222222232222301221112222222222222222222222222222222222222230121111112223222222222222212112222222222222222230221221222122402222222222212221121121212122222222242222022222422222222222111222222222222222222122222222222222222224022242222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_60_61 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 60 61
    0x222222222122221121111421121212222422235551111111111111111111111113555320220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_61_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 61 62
    0x2222223333333311111111111111114111313331333520222422222211111222223333322222211111111111111112222222222240222224223333311111111111111111111113133355202220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_62_63 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 62 63
    0x24222221222222221211211111111111111122222222223011111112111121214222222222222222221121222222222222222223011213333222221111111111111211111122222222230442212440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_63_65 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 63 65
    0x24222222322222331111111111111111111133333333552022122111211122212122224222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_65_66 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 65 66
    0x2113433311111111111111111111111133333320111222323311111111111111111111113333333320111111111111112112111112143333331111111111111111111111333333320111450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_66_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 66 67
    0x2242243313111111111111111111111133333333202221122222222222211111111112221222222222240222121111111222224222221111111111111111111111111111111111002220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_67_68 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 67 68
    0x44441111111111111111111111444444102222222221111111111111111111111223222223022222221111111111111111111222222222301114111112222222222222222222222222222222222230411112232222222221111111111222122222222220112222222222222222111112222222222222230112222222211111111111111111112222222230222222211111111111111111211112222223014222222111111111111111111111111222223022221111111111111111111111121222230221211111111111111111211111122223040 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_68_70 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 68 70
    0x212321111121122111111221222222211111111111111111111222222220223222244441111111111111111111111111444202032222222223222212211111111111121112222222340222112121111121211122244333111111111111111111111111333332022220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check64_70_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 64 70 71
    0x22242221241111111211112222222122111111111111112212222224031224244441111111111111111111111111444002220 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover64 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 64 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check64_0_31)
      (GCov.of check64_31_33))
      (GCov.app (GCov.of check64_33_34)
      (GCov.app (GCov.of check64_34_36)
      (GCov.of check64_36_37))))
      (GCov.app (GCov.app (GCov.of check64_37_38)
      (GCov.of check64_38_40))
      (GCov.app (GCov.of check64_40_43)
      (GCov.app (GCov.of check64_43_51)
      (GCov.of check64_51_57)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check64_57_60)
      (GCov.of check64_60_61))
      (GCov.app (GCov.of check64_61_62)
      (GCov.app (GCov.of check64_62_63)
      (GCov.of check64_63_65))))
      (GCov.app (GCov.app (GCov.of check64_65_66)
      (GCov.of check64_66_67))
      (GCov.app (GCov.of check64_67_68)
      (GCov.app (GCov.of check64_68_70)
      (GCov.of check64_70_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_0_32 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 0 32
    0x2211111111111111111111111111111111100222211212222222212221111111111221222222224022112111111222222222222022222212222212222111111111111112221222224022111111121111221222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_32_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 32 34
    0x2222222122122121112121212122122211111111111111111111111111111111111002222022222222422222222211111111111111112112222222202122222222222222212222122222222222222402111211212222212222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 34 36
    0x11111111111111111111111111111111004222222222222222111111111111111111222222212402112212111112222222222222212222222222222222222223021222122222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 36 37
    0x2222222222211111111111111111111111113113113320422223333111111111131111111113333333320222222111212222222222212222221222222221222222222402222122212222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_37_38 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 37 38
    0x21222222222111111111111111221222222222222221121222222222222222230121222223222112121111111111111112222222230212222222311111111111111111111112323333022240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_38_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 38 39
    0x11143331311111111111111111111111333333201112222313311111111111111111111133333333201222222222111111111111111121112222333320222222222111111111111111111112222333320111111121111111122222222222111211111111111122322222222042223222211111111111111111111222222322011111122450 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_39_42 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 39 42
    0x222224222222241222222222222222111111122222222222222340112112212222222222222220233313311111111111111111111113331320222222222222112211122121122222222222202222222222222222211211141122122222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_42_47 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 42 47
    0x222422222121222212111122222222222222224022222222222222222211112222222222222222202242222333323333333333111113333333233333333302222122211141111212222224233333333333133311111111333333333333320222240222223233333333331333111111333333333333333202112221121114112221222222222222240222222222212222222232333333233111113333333333333333302112111222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_47_56 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 47 56
    0x22221222122122111111111111222222222122502222222222222222222112222222222222222220222222222222222221122222222233333333333333331113131333332333333333022222222220222222222222222222222222222222222222222022222222222222212222122222222222222222202222222222222222222222222222222222222220222222222122122221111222212212222222225022222222222222212222222222222222222222202222222224222222212212212222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_56_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 56 60
    0x222223333333331111111131113113133333333333203331331331111111311111111133331333133202222221122222222222221211111222222222322222224021112212111222222233313331111111111111111111113333333202222022222222222222221121122122222222222222202222222222222222112112233333332333113311111131113333323332222022222222222222202223333333333133111131133333333333333330222222222222121112222122222222222420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_60_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 60 62
    0x22222222212122111211122121222222222222202122212222111111111111112111122222222150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_62_63 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 62 63
    0x2222222222222222321111111111111111121222222222402121211121121222412231333133151111111111111111111133133252023333111111111111111111111111111111125202222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_63_64 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 63 64
    0x22222222122222222222222222212111111222222223222222240211112411111222233311111111111111111111111111111132252022222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_64_66 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 64 66
    0x22242222221222112111121212212233111111111111111111111111113111121252022233133111111111111111111111111313315203333311111111111111111111111133335202555151111111111111111111151555552020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_66_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 66 67
    0x2222222233311111111111111111111113333333120212112212222222222222222222222222222222222222401211121112222222221112211111111112212222222222402122433333311111111111111111111113333322202222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_67_68 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 67 68
    0x11143333111111111111111111111111333333201122222211111111111111111111112222222201122222222111111111111111111222222322201222222221221111111111121212222222222011111222222222222221222222222222222222222011122222222122211111111112222222222222201111122222211111111111111111111122222222201145333311111111111111111111111333322201111150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_68_70 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 68 70
    0x11221111122222211111111111111111111222222220111111122222222222211111111222212222222220111111111111412150222222212112222111111222222222212211111111222221222222240221212222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check65_70_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 65 70 71
    0x22222231212222222222222212222122222222222224021122211141122222212211111111111111212122222401222222320 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover65 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 65 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.app (GCov.of check65_0_32)
      (GCov.of check65_32_34))
      (GCov.app (GCov.of check65_34_36)
      (GCov.of check65_36_37)))
      (GCov.app (GCov.app (GCov.of check65_37_38)
      (GCov.of check65_38_39))
      (GCov.app (GCov.of check65_39_42)
      (GCov.app (GCov.of check65_42_47)
      (GCov.of check65_47_56)))))
      (GCov.app (GCov.app (GCov.app (GCov.of check65_56_60)
      (GCov.of check65_60_62))
      (GCov.app (GCov.of check65_62_63)
      (GCov.of check65_63_64)))
      (GCov.app (GCov.app (GCov.of check65_64_66)
      (GCov.of check65_66_67))
      (GCov.app (GCov.of check65_67_68)
      (GCov.app (GCov.of check65_68_70)
      (GCov.of check65_70_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_0_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 0 34
    0x11114412232221111111111111111111111122222201111121121111111121121111215022222221122121121112111112422122222022221111121112111224222222222222222222222222222223011112111211222440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_34_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 34 37
    0x222222221222222222212211111111111111111222212222202111111121222112122222222022222222222222221111111111111111111221222224022212122222222222122212212122222212222222401111112222222222212221111111222221222222240211222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_37_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 37 39
    0x121211411112111111112111111211333331331311111111111111111111332323201212225022222222231111111111111111111111111111113320241112121111112112212223333333311111111111111111111113333322022222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_39_40 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 39 40
    0x111211111111111111111111111111111130441111211111111112111111111111111111113302211111111111111111111111112111111333022112111211111111111111111111111223330111122212222221112111111121111122222222230122222212221111111111111121122122212330111111111114111111111111111111111111111111112112223014111511111111111211111111111111111113301170 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_40_44 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 40 44
    0x233333133111311131111131131333133320222222222222222121112222222222222222013333333333311111131111133333333332022222222112111111111112122221212222502112222111111111111111111111133333333331111111111111111113333333320122222250222222222412211211222212222222222222333333113313111111111133133333332020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_44_52 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 44 52
    0x22224222222222221222222222122222222224022222222222222222222222222222222222222022222222222222222222222222222222333333333333333333313333333333333333302222202222222222212222122222222221222222222502222233333333333333113313333333333333333330222122222212111222222222222333333333333333333333333333333333333022220221222212122222211111111212222222122250222222222221222211121122222222222224220222222222422222211111222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_52_59 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 52 59
    0x222212222214211112111112122212212222240222333333133331111111111131333333333332022221212111111121112112222222212250233333333333333333333333333333333230222222222222211111222222222233333333333333311111133331133333333330222222202222222222222221112122222222222222222202222222222222221222122222222222222222202222222223333333333333333333333333333333333333022222222222222222222222222220222222222222222222222222222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_59_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 59 62
    0x2222222222222111122142112222222222223333311111111111111111111111333320202222222222222211121222222222222222212112222222222222222240222222222222221111111222222222222222401221122222222222021222233333333333313111111313333333333333320212222121121111112222221222233333333331311311111133333333333320440 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_62_64 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 62 64
    0x2222222222222111111121122222122311111111111111111111111111111111111002222220222222222122222222222212111111111112121222222222401121211121211123333222211111111111111111111222222222022233331131111111111111111113111111111220222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_64_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 64 67
    0x11133333111111111111111111131112333333201211122222221211111111111111111222222222220111111111111111111123333133131111111111111111111123332222011111450222222222112112111211122122222422333333111111111111111111111113313312022220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_67_68 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 67 68
    0x1111111111111111111111111111111130111211111111111112111111111111111301112111111111111111111111111111111111130221111111111111111111111111111111113022211111111112111111111111111111111301222222221122111111112111122222222223011111111111111222222212111121111111112111222212223011111111111111111111111111111111111121230111111111111111111111111111111121111130170 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_68_70 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 68 70
    0x222221122222222112111111111111111222222222402211112222222222221222122122222222222224011111222112232211111111111111111111111123222202222333111111111111111111111111113312020222222112122222222221111111111112222222222324021112111121122141222422420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check66_70_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 66 70 71
    0x21211111111111111211111111111433311111111111111111111111111333201150 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover66 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 66 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.of check66_0_34)
      (GCov.app (GCov.of check66_34_37)
      (GCov.of check66_37_39)))
      (GCov.app (GCov.of check66_39_40)
      (GCov.app (GCov.of check66_40_44)
      (GCov.of check66_44_52))))
      (GCov.app (GCov.app (GCov.of check66_52_59)
      (GCov.app (GCov.of check66_59_62)
      (GCov.of check66_62_64)))
      (GCov.app (GCov.app (GCov.of check66_64_67)
      (GCov.of check66_67_68))
      (GCov.app (GCov.of check66_68_70)
      (GCov.of check66_70_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_0_34 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 0 34
    0x222222222222211111111111111111111111121220042212112121111122221422222041212111211111212222222222122222222222222222222230111111111211422222111111111111112111111111122302223211111111111111111111111111223040 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_34_36 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 34 36
    0x11112333311111111111111111111113133333201111121122232222222211111111111222221222222011111111111111211211150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_36_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 36 37
    0x233331111111111111111111111111333320411111111111111111111111111113111111002222222222211111111111111111212222222240211211111111222222222222222212211222222222222224012122222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_37_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 37 39
    0x2222211111111111111111111111111111111111002212122111112222222222212222222222222222222222230211211222222222222221111111111112222222222401122224233333311111111111111111111133333202022222242222222221211212221122222333333311131111111111111111111333332022220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_39_40 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 39 40
    0x22222222211122221222222222121111122222221222223301111222322222222222222222222222122222223011111111222222222222222121111122222222222223041422111115115111111111111111115111111136022333333333311111111113113333333332040 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_40_44 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 40 44
    0x22223331333131131311111113133113333133320222222221211111212222222222222220222222222222221121211122222222222222202222222222223333111111111111111111133333333201222112222222222222222221222222222222222240212121112222222222222012242411111211111111411111111123333333331111111111111111113333333320333133133111111111111111111131333332022250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_44_55 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 44 55
    0x2222222222222222222222222222222222222022222222222222222221122222222422222140222222222222222122222222222222222222402222222221222222222222222222222422224022222233333333333133333333333333333333333302222222222222222222222222222220222222222222222222222222222222224222202222222222222222222222222222222222222022222222222222221211112222222222222220222222222222222121122222222222222222202222222222222221212222222222222222222022222222222212211111212222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_55_61 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 55 61
    0x333333333311111111111333333333332022222222221121112112112221224222224402221222222221111111221112222222222224022222222222222111112212333333333111111111111111113333333322022233333331311131111111111133133323332202222222333333111111111111111311111333312020222222222112141111121111122242122222502222222222222222211212222222222222222022222222222222211122222222422222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_61_64 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 61 64
    0x222231311111111111111111111111111111111002221222222222222111111111112112222222222401211111121112211122333333111111111111111111111113333222042222202222221111211211111211111111212212225022222222214221121211111211222223333333111311111111111111113333333220222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_64_65 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 64 65
    0x2233331131111111111111111111133333332022242212121121222222222222222222222221222222222223022211212222222222121111111111122222222222240222233111111111111111111111111111111122202222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_65_66 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 65 66
    0x12122211111111122222222222222221222222222222222222301111111112222222122212211111212222222222322130112232322311111111111111111111111222222304224240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_66_69 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 66 69
    0x222222121222211111111121211122222222033111111111113111111111111123333201112111112222222211111111111111111122222222220112111111111112113232221111111111111111111112222222220333333111111111111111111111123332232011111150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check67_69_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 67 69 71
    0x222121221111221111122212222222221111111111111122122222240121222222201111112111211111111111111111222211111111111111111111111122322201111150 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover67 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 67 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.of check67_0_34)
      (GCov.app (GCov.of check67_34_36)
      (GCov.of check67_36_37)))
      (GCov.app (GCov.of check67_37_39)
      (GCov.app (GCov.of check67_39_40)
      (GCov.of check67_40_44))))
      (GCov.app (GCov.app (GCov.of check67_44_55)
      (GCov.app (GCov.of check67_55_61)
      (GCov.of check67_61_64)))
      (GCov.app (GCov.app (GCov.of check67_64_65)
      (GCov.of check67_65_66))
      (GCov.app (GCov.of check67_66_69)
      (GCov.of check67_69_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_0_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 0 37
    0x2222222222222211111111111111111111212222240122111111111222222222222222222222222222222222230111121222222222022222222222111111121211122122222222012111211211111111111111111411211333311111111111111111111113111332050 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_37_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 37 39
    0x22222422212221111112111122112222222202222422222212111111111111111111112222222402222222222122111111111111211222222224021212222222222222222222222222222222322223011222222222222221221222222222222222240111112122222211111111111111111111111111111111100220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_39_41 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 39 41
    0x22233333111111111111111111111113333332022222222121111221112122222233333333111111111111111111113333332022220222242122121212111111121211222222222211111111111111111111222222402222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_41_45 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 41 45
    0x22333333333313311111111333333333333330222222222221122121122222222222222022222222222221112222222222222222211222222222222222240212122222222222333333331113311111111113113333333202202222222222222212122211222222222222220112122111132222222111111111111111111122222332011111112222222222222221221212222222222222201111111132222222111111111111111111122222332012333333331113111111131111111133333320111250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_45_56 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 45 56
    0x21222222222122121121122222242222222502222222222222222222222222222222222220222222222222222222222222222222222222022222222222222222222222222222222222202222221222212212222222222222222223333133333333333333333333333313332024022222222222222222222222222222222222202222222333333333333333333333313333333333330222222222222222222222222222202222222222222222222222222222222222220222222222222222211112222222222222222012222222222222112121212221222122222402222222222222211211211222222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_56_62 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 56 62
    0x222222212222212122211222222222222222022222222222221111221212222222222222202222222222222111122112222222222221111111111222222222222240123322323322112111141111112233232212402222333333133311111111111131111333333220222333333131111111311111111111333332020222222222222221111111222222222222233333331331111111111111111333333202022222222222221112221122222222222222202222222242222222212112222122222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_62_65 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 62 65
    0x2233331111111111111111111111113133332011232221111111111111111111112121222220111211111111111111111211111115022222422222221142122222222222221211221222222222322224011112222222231333111111111111111111111111133112022220224222212222111222122222222222222122122222222222222224012121222224222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_65_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 65 67
    0x222222221211221111121112211212222222021333311111111111111111311111113333320333311111111111111111111113113333320111112111111111111111112111121150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_67_70 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 67 70
    0x222222112211111112212222111422222220111133311111111111111111111111133333320111112222222222111111111111211222222222201111111111111111122322111111111111111111111112222222013333311111111111111111111111133322201111150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check68_70_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 68 70 71
    0x23311111111111111111111111131333320221221122111111241114122222111111111111111111111222222202222222220 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover68 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 68 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.of check68_0_37)
      (GCov.of check68_37_39))
      (GCov.app (GCov.of check68_39_41)
      (GCov.app (GCov.of check68_41_45)
      (GCov.of check68_45_56))))
      (GCov.app (GCov.app (GCov.of check68_56_62)
      (GCov.of check68_62_65))
      (GCov.app (GCov.of check68_65_67)
      (GCov.app (GCov.of check68_67_70)
      (GCov.of check68_70_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69_0_37 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 69 0 37
    0x222222221111111111111111111111221222230411222222222212212111122122222222222330121111211111112112122222221111111211111111111112222230222221211111111111111111111121222302224022222212222222211111111111111122212222240222122222111111111111112221222224021111111111122222222222222112222122222222222402122211222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69_37_39 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 69 37 39
    0x2222211111111111111111111111111111111100221421121111222222222222222222222222122222222301212212222222211211111111111112122222224012222222202242111121111111111111141222222222222211112121222222222222301111222240 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69_39_42 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 69 39 42
    0x224222222221111112222212222222222220422222222221111112222121212222222220122221111111111111111111111211222330222311111111111111111112111112233302411111112111112111111122222122212221211112121222222222230222222333333111111111113111111111133332040 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69_42_51 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 69 42 51
    0x2222222222222222222222222222222222202222222222222122112222221221222222402222222222222222222222222222222222202222222212222111111112122222222222402222222121212111111111222222222222402222222222212122222222222221122121222222223222240112211122222222222220422222222222421111211122222222222220222222222222211111211122222222222220333333333111111111111313333333332022222211111111111211111111212211250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69_51_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 69 51 60
    0x22222333333333331111111113333333333333302222221111222212122233333333333311111111133333333333330222222220222222222222111112111122122222222240223333333333311331111133333333333333022222222221122212122222222222222022222222222222222222222222222222222022222222221222222112121222222222224022222222222222222222222222222222222022222222222222222222222222222222222022222222222222222222222222222222222042222333333333133333333333333333333233302222222222222222222222223333333333133333333333333333332333022220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69_60_65 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 69 60 65
    0x12233333131111111111111111111333133320221211111111121111121122133333311111113111111111111133333320211250222221211111112222222222222222222222222222222223011112222222222222222222222222222222223011132222222222211112121122222222222230111222222240222222222222111112111222222222222220222222211111111112111111112212122250222221211111111112111111112222222250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69_65_67 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 69 65 67
    0x222221212222222222212211111111121221222222224011211221112121221221111111111111111111111111111111110022202222122222221221111121221222322211111111111111111111112122222204222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69_67_68 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 69 67 68
    0x11333111113111111111111111111133333201111111111111122222222222212222221222222222222220111112222211111111111111111111122223222022222221121111111111111112222222220122322211211111111111111111112223220113313111111111111111111111111133322033331111111111111111111111113333320133331311111111111111111111311333320150 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check69_68_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 69 68 71
    0x22212212211111121211111242222222220222222212121211111121221222222222220 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover69 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 69 0 71 :=
  (GCov.app (GCov.app (GCov.app (GCov.of check69_0_37)
      (GCov.of check69_37_39))
      (GCov.app (GCov.of check69_39_42)
      (GCov.of check69_42_51)))
      (GCov.app (GCov.app (GCov.of check69_51_60)
      (GCov.of check69_60_65))
      (GCov.app (GCov.of check69_65_67)
      (GCov.app (GCov.of check69_67_68)
      (GCov.of check69_68_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check70_0_38 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 70 0 38
    0x3221111111111111111111111311122230222112222231222211121122112222222232230211212114111111111141222224022222223311111111111111111111111112232021221211111111121111221222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check70_38_42 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 70 38 42
    0x12222111111211411111112121242222240222222122221111212111221212222222201222111121111111112121112141113333111111111111111111111111113320115013331111311111111111111111113133320433311111111111111111111111111333201111112111111111111111211112250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check70_42_48 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 70 42 48
    0x222222222222211112111122222222222202222222222222122121212222222222222022222222222111121221212222222222220222222222211211111111111122222222222211112111112222222222302222222403333333333311111111113133333333320124333333333111111111111133333333320111222222222222211111111122222222223301211122222232232211111111132222222232201111111111122111214021221333333333311111111111113333333332021211111111111111111221222250 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check70_48_60 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 70 48 60
    0x222222122221212121122212222222222202222222222212122211212333323333331311111111332333333233022222222222022222222222222222222221222223333333333331131111313333333333340222220222222222222222222212221242222222403333333333333333133133333333333330222222222222222222222222222222222022222222222221221212112223333233333333333333333333333333320222222240222222222222222222222222222222222202222212222221212222121222222222225022222222222222222222222222222222220222222222222122222222222222222222202222222222222222222222222222222222022222222222222221222222212222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check70_60_66 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 70 60 66
    0x222221222122112111211122221222222202122211211111111111111112212222231111121111111111111111222223022214022221222211211111111111222333333333311111311111113333333232022222240222222222222212111212222222222222202222222111111111111111111212223333331331111111111111133333333320225022222222222121112111112222222222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check70_66_69 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 70 66 69
    0x222212121211122222222222221211122222222222222401112222222222122222222222222222222230111211122222211111111111111111111122222220222221111111111111111111111222224022222201111111411111111111111111411113331111111111111111111111311133320415022222222221111111111111222122222220 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check70_69_71 : gRange 36 8 [23,11,13,5,7,17,19,29,31] 6 70 69 71
    0x12114111111111111111111112112211150 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem cover70 : GCov 36 [23,11,13,5,7,17,19,29,31] 6 70 0 71 :=
  (GCov.app (GCov.app (GCov.of check70_0_38)
      (GCov.app (GCov.of check70_38_42)
      (GCov.of check70_42_48)))
      (GCov.app (GCov.app (GCov.of check70_48_60)
      (GCov.of check70_60_66))
      (GCov.app (GCov.of check70_66_69)
      (GCov.of check70_69_71))))

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H4_R1.H4 := by
  intro i hi hl
  interval_cases i
  exacts [GCov.seed (i := 61) r36 (by decide) cover61,
    GCov.seed (i := 62) r36 (by decide) cover62,
    GCov.seed (i := 63) r36 (by decide) cover63,
    GCov.seed (i := 64) r36 (by decide) cover64,
    GCov.seed (i := 65) r36 (by decide) cover65,
    GCov.seed (i := 66) r36 (by decide) cover66,
    GCov.seed (i := 67) r36 (by decide) cover67,
    GCov.seed (i := 68) r36 (by decide) cover68,
    GCov.seed (i := 69) r36 (by decide) cover69,
    GCov.seed (i := 70) r36 (by decide) cover70]
