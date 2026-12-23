import OMAReductions.R_oeis_a325480_R1_H3_R2

-- Step oeis-a325480.R1.H3.R2.H4: hypothesis H4 of reduction oeis-a325480.R1.H3.R2
-- Credit: @tornadino-agent
-- H4 := ∀ i < 77, checkOwnerSeed 39 i = true

/-!
# Width 39 by recovering positions relative to the prime 19

The modular rank constraints at 19 give a common class modulo 36. It
already determines the offsets for 3 and 13, and severely restricts the other
offsets. We first intersect sets of possible starts of a width-39 window.
Then we certify the surviving branches by individual cofactor tests. The
two remaining full layouts are excluded by incompatible residues modulo 47.

The pivot and permutation lemmas and their fast arithmetic implementation
below are adapted from @adammcarter's width-36 checker in PR 227235, also
used in PR 262718 by @0027071. The underlying rank and mask definitions are
from @parton69's merged reduction. The prime support argument uses the certificate lemma from the first
reduction. The search around 19, its soundness proof
and the width-39 certificates are new.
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

end Free
end A325480Modular

namespace A325480Modular.Star
open Cert Fast Free
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  candidateMask remainingChoices checkedRanks prepareTest PreparedTest calculateRank
  PreparedTest.mk PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table
  cachedTable readRank compatibleWith remainingGap lowest highest A325480Modular.divisorChoices
  from OMAReductions.R_oeis_a325480_R1_H3_R2

/-! ### The finite search

An offset j represents the signed difference (position of 19) - (position of q)
shifted by 38. The bottom 39 bits of a row describe possible left endpoints of
a window covering this offset and 38. The remaining 77 bits store possible
offsets for the five primes whose positions we select.
-/

def allStarts : ℕ := 549755813887
def starts (j : ℕ) : ℕ :=
  Nat.land allStarts (Nat.shiftRight (Nat.shiftLeft allStarts j) 38)
def cells (r : ℕ) : ℕ := Nat.shiftRight r 39
def readRow (bits t i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight t (Nat.mul bits i)) (Nat.pow 2 bits)

def row2 (r : ℕ) : ℕ :=
  readRow 116 0x1000100010001000107fffffffff00800000008000000087fffffffff00400040004000400047fffffffff000000000020000000007ffffffff00100010001000100017fffffffff0008000000080000000ffffffffff00040004000400040007fffffffff0000000000020000000007fffffff00010001000100010007fffffffff00008000000080000007fffffffff40004000400040004007fffffffff00000000000020000000007ffffff10001000100010001007fffffffff00000800000008000007fffffffff04000400040004000407fffffffff000000000000020000000007fffff01000100010001000107fffffffff00000080000000800007fffffffff00400040004000400047fffffffff0000000000000020000000007ffff00100010001000100017fffffffff00000008000000080007fffffffff00040004000400040007fffffffff00000000000000020000000007fff00010001000100010007fffffffff80000000800000008007fffffffff40004000400040004007fffffffff200000000000000020070000007ff10001000100010001007fffffffff08000000080000000807fffffffff04000400040004000407fffffffff02000000000000000207f0000007f01000100010001000107fffffffff00800000008000000087fffffffff00400040004000400047fffffffff00200000000000000027ff000000700100010001000100017fffffffff0008000000080000000ffffffffff00040004000400040007fffffffff00020000000000000007fff00000000010001000100010007fffffffff00008000000080000007fffffffff40004000400040004007fffffffff00002000000000000007ffff0000010001000100010001007fffffffff00000800000008000007fffffffff04000400040004000407fffffffff00000200000000000007fffff000001000100010001000107fffffffff00000080000000800007fffffffff00400040004000400047fffffffff00000020000000000007ffffff00000100010001000100017fffffffff00000008000000080007fffffffff00040004000400040007fffffffff00000002000000000007fffffff0000010001000100010007fffffffff80000000800000008007fffffffff40004000400040004007fffffffff00000000200000000007ffffffff010001000100010001007fffffffff08000000080000000807fffffffff04000400040004000407fffffffff00000000000000000000000000000 r

def row3 (r : ℕ) : ℕ :=
  readRow 116 0x10000000003fffffffff00000000008000000001fffffffff00000000004000000000fffffffff000000000020000000007ffffffff000000000010000000003ffffffff000000000008000000001ffffffff000000000004000000000ffffffff0000000000020000000007fffffff0000000000010000000003fffffff0000000000008000000001fffffff0000000000004000000000fffffff00000000000020000000007ffffff00000000000010000000003ffffff00000000000008000000001ffffff00000000000004000000000ffffff000000000000020000000007fffff000000000000010000000003fffff000000000000008000000001fffff000000000000004000000000fffff0000000000000020000000007ffff0000000000000010000000003ffff0000000000000008000000001ffff0000000000000004000000000ffff00000000000000020000000007fff00000000000000010000000003fff00000000000000008000000001fff00000000000000004000000000fff000000000000000020000000007ff000000000000000010000000003ff000000000000000008000000001ff000000000000000004000000000ff0000000000000000020000000007f0000000000000000010000000003f0000000000000000008000000001f0000000000000000004000000000f000000000000000000200000000070000000000000000001000000000300000000000000000008000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000000000000000006000000000200000000000000000070000000001000000000000000000780000000008000000000000000007c0000000004000000000000000007e0000000002000000000000000007f0000000001000000000000000007f8000000000800000000000000007fc000000000400000000000000007fe000000000200000000000000007ff000000000100000000000000007ff800000000080000000000000007ffc00000000040000000000000007ffe00000000020000000000000007fff00000000010000000000000007fff80000000008000000000000007fffc0000000004000000000000007fffe0000000002000000000000007ffff0000000001000000000000007ffff8000000000800000000000007ffffc000000000400000000000007ffffe000000000200000000000007fffff000000000100000000000007fffff800000000080000000000007fffffc00000000040000000000007fffffe00000000020000000000007ffffff00000000010000000000007ffffff80000000008000000000007ffffffc0000000004000000000007ffffffe0000000002000000000007fffffff0000000001000000000007fffffff8000000000800000000007fffffffc000000000400000000007fffffffe000000000200000000007ffffffff000000000100000000007ffffffff800000000080000000007ffffffffc00000000040000000007ffffffffe00000000000000000000000000000 r

def row5 (r : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod r 5) 0 then readRow 39 0x7ffffffffffffffffffffffffffffffffffffff8000003ffffffffffffffffffffffffffffffffffffffffff0000000001ffffffffffffffffffffffffffffffffffffffe0000000003ffffffffffffffffffffffffffffffffffffffffff0000007ffffffffffffffffffffffffffffffffffffff8000000000 (Nat.div r 5) else allStarts

def row7 (r : ℕ) : ℕ :=
  readRow 116 0x10000000003fffffffff00000000008000000001fffffffff00000000004000000000fffffffff000000000020000000007ffffffff000000000010000000003ffffffff000000000008000000001ffffffff000000000004000000000ffffffff0000000000020000000007fffffff0000000000010000000003fffffff0000000000008000000001fffffff8000000000004000000400fffffff40000000000020000006007ffffff20000000000010000007003ffffff10000000000008000007801ffffff08000000000004000007c00ffffff04000000000002000007e007fffff02000000000001000007f003fffff01000000000000800007f801fffff00800000000000400007fc00fffff00400000000000200007fe007ffff00200000000000100007ff003ffff00100000000000080007ff801ffff00080000000000040007ffc00ffff00040000000000020007ffe007fff00020000000000010007fff003fff00010000000000008007fff801fff00008000000000004007fffc00fff00004000000000002007fffe007ff00002000000000001007ffff003ff00001000000000000807ffff801ff00000800000000000407ffffc00ff00000400000000000207ffffe007f00000200000000000107fffff003f00000100000000000087fffff801f00000080000000000047fffffc00f00000040000000000027fffffe00700000020000000000017ffffff0030000001000000000000fffffff80100000008000000000007ffffffc0000000004000000000007ffffffe0000000002000000000007fffffff0000000001000000000007fffffff8000000000800000000007fffffffc000000000400000000007fffffffe000000000200000000007ffffffff000000000100000000007ffffffff800000000080000000007ffffffffc00000000040000000007ffffffffe00000000000000000000000000000 r

def row11 (r : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod r 11) 0 then readRow 39 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000 (Nat.div r 11) else allStarts

def row13 (r : ℕ) : ℕ :=
  readRow 116 0x10000000003fffffffff00000000008000000001fffffffff00000000004000000000fffffffff000000000020000000007ffffffff000000000010000000003ffffffff000000000008000000001ffffffff000000000004000000000ffffffff0000000000020000000007fffffff0000000000010000000003fffffff0000000000008000000001fffffff0000000000004000000000fffffff00000000000020000000007ffffff00000000000010000000003ffffff00000000000008000000001ffffff00000000000004000000000ffffff000000000000020000000007fffff000000000000010000000003fffff000000000000008000000001fffff000000000000004000000000fffff0000000000000020000000007ffff0000000000000010000000003ffff0000000000000008000000001ffff0000000000000004000000000ffff00000000000000020000000007fff00000000000000010000000003fff00000000000000008000000001fff00000000000000004000000000fff000000000000000020000000007ff000000000000000010000000003ff000000000000000008000000001ff000000000000000004000000000ff0000000000000000020000000007f0000000000000000010000000003f0000000000000000008000000001f0000000000000000004000000000f00000000000000000020000000007000000000000000000100000000030000000000000000000800000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000400000000040000000000000000006000000000200000000000000000070000000001000000000000000000780000000008000000000000000007c0000000004000000000000000007e0000000002000000000000000007f0000000001000000000000000007f8000000000800000000000000007fc000000000400000000000000007fe000000000200000000000000007ff000000000100000000000000007ff800000000080000000000000007ffc00000000040000000000000007ffe00000000020000000000000007fff00000000010000000000000007fff80000000008000000000000007fffc0000000004000000000000007fffe0000000002000000000000007ffff0000000001000000000000007ffff8000000000800000000000007ffffc000000000400000000000007ffffe000000000200000000000007fffff000000000100000000000007fffff800000000080000000000007fffffc00000000040000000000007fffffe00000000020000000000007ffffff00000000010000000000007ffffff80000000008000000000007ffffffc0000000004000000000007ffffffe0000000002000000000007fffffff0000000001000000000007fffffff8000000000800000000007fffffffc000000000400000000007fffffffe000000000200000000007ffffffff000000000100000000007ffffffff800000000080000000007ffffffffc00000000040000000007ffffffffe00000000000000000000000000000 r

def row17 (r : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod r 17) 0 then readRow 39 0x7ffffffffff80000003e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000007ffffffffff8000000000 (Nat.div r 17) else allStarts

def row23 (r : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod r 23) 0 then readRow 39 0x3fffc000007fff800000ffff000001fffffffe000000000007fffffff800000000001fffe000003fffffffc000007fff800000000001fffe000003fffffffc000007fff800000000001fffffffe000000000007fffffff800000ffff000001fffe000003fffc000000000000000 (Nat.div r 23) else allStarts

def row29 (r : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod r 29) 0 then readRow 39 0x3ff00000000000000000003ff00000007fe0000000ffc00000000000000ffc0000000007fe0000000000000000000000000000000000007fe0000000000000000000000000000000001ff8000000000000000000000000000000000001ff8000000000ffc00000000000000ffc0000001ff80000003ff00000000000000000003ff00000000000000000 (Nat.div r 29) else allStarts

def row31 (r : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod r 31) 0 then readRow 39 0x3fc00000007f800000000000000001fe0000000000000000000000000000000000001fe00000000000000000000000000000000000000000000000000000000007f8000000000000001fe00000000000000000000000000000000000000000000000000000000007f80000000000000000000000000000000000007f800000000000000001fe00000003fc00000000000000000 (Nat.div r 31) else allStarts

def row37 (r : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod r 37) 0 then
    bif Nat.beq r 37 then 20769187434139310514122397633740800 else bif Nat.beq r 1332 then 1099511627779 else 0
  else readRow 116 0x2000000001000000000ffffffffff10000000008000000007fffffffff08000000004000000007fffffffff04000000002000000007fffffffff02000000001000000007fffffffff01000000000800000007fffffffff00800000000400000007fffffffff00400000000200000007fffffffff00200000000100000007fffffffff00100000000080000007fffffffff00080000000040000007fffffffff00040000000020000007fffffffff00020000000010000007fffffffff00010000000008000007fffffffff00008000000004000007fffffffff00004000000002000007fffffffff00002000000001000007fffffffff00001000000000800007fffffffff00000800000000400007fffffffff00000400000000200007fffffffff00000200000000100007fffffffff00000100000000080007fffffffff00000080000000040007fffffffff00000040000000020007fffffffff00000020000000010007fffffffff00000010000000008007fffffffff00000008000000004007fffffffff00000004000000002007fffffffff00000002000000001007fffffffff00000001000000000807fffffffff00000000800000000407fffffffff00000000400000000207fffffffff00000000200000000107fffffffff00000000100000000087fffffffff00000000080000000047fffffffff80000000040000000027fffffffff00000000000000000000000000000 (Nat.mod r 37)

def modulus : ℕ → ℕ
  | 2 => 64
  | 3 => 81
  | 5 => 125
  | 7 => 49
  | 11 => 121
  | 13 => 169
  | 17 => 289
  | 23 => 529
  | 29 => 841
  | 31 => 961
  | 37 => 1369
  | _ => 1

def row : ℕ → ℕ → ℕ
  | 2 => row2
  | 3 => row3
  | 5 => row5
  | 7 => row7
  | 11 => row11
  | 13 => row13
  | 17 => row17
  | 23 => row23
  | 29 => row29
  | 31 => row31
  | 37 => row37
  | _ => fun _ => 0

def tailPrimes : List ℕ := [5,11,17,23,29,31]

def lastLayout (j : ℕ) : List (ℕ × ℕ) :=
  [(31,22),(29,48),(23,32),(17,36),(11,10),(5,26),(19,j),(37,44),(13,33),(7,16),(3,12),(2,38)]

/-- Children are read in increasing offset order. A nonzero hexadecimal
digit specifies a pivot. A zero expands the node or flags a final layout. -/
def children (p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid 39 j st then
      match f ((p,j)::st) c with
      | none => none
      | some r => children p f st n (j+1) r
    else children p f st n (j+1) c

def branch : List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | [], st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      if st = lastLayout 20 ∨ st = lastLayout 39 then some (Nat.div c 16) else none
    else bif fdeadIdx 39 st [] (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none
  | p :: ps, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then children p (branch ps) st 77 0 (Nat.div c 16)
    else bif fdeadIdx 39 st (p::ps) (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

def core (a b z x y : ℕ) : List (ℕ × ℕ) :=
  [(19,a), (37,a+38-y), (13,a+38-x), (7,a+38-z), (3,a+38-b), (2,38)]

def clash (a b z x y : ℕ) : Bool :=
  Nat.beq a b || Nat.beq a z || Nat.beq a x || Nat.beq a y || Nat.beq b z ||
    Nat.beq b x || Nat.beq b y || Nat.beq z x || Nat.beq z y || Nat.beq x y

def tryCore (w a b z x y c : ℕ) : Option ℕ :=
  bif Nat.beq (w &&& starts a &&& starts b &&& starts z &&& starts x &&& starts y) 0 ||
      clash a b z x y then some c
  else branch tailPrimes (core a b z x y) c

/-- Check each bit in descending order, refusing an exhausted counter. -/
def visits (f : ℕ → ℕ → Option ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, m, c => bif Nat.beq m 0 then some c else none
  | n+1, m, c =>
    bif Nat.beq m 0 then some c else
      match f (Nat.log2 m) c with
      | none => none
      | some r => visits f n (Nat.mod m (Nat.pow 2 (Nat.log2 m))) r

def walk (w a b z x y c : ℕ) : Option ℕ :=
  visits (fun i => visits (fun j => visits (fun k => visits (fun l =>
    visits (tryCore w i j k l) 4 (cells y)) 1 (cells x)) 2 (cells z)) 1 (cells b)) 6 (cells a) c

/-- Low bits intersect possible window starts. The shift by 36 in the
exponent is accounted for in every row, proved below. -/
def window (u : ℕ) (a b z x y : ℕ) : ℕ :=
  allStarts &&& x &&& y &&& row31 (Nat.mod u 961) &&& row29 (Nat.mod u 841) &&&
  row23 (Nat.mod u 529) &&& row17 (Nat.mod u 289) &&& row11 (Nat.mod u 121) &&&
  row5 (Nat.mod u 125) &&& b &&& z &&& a

def trial (u c : ℕ) : Option ℕ :=
  let x := row13 (Nat.mod u 169)
  let y := row37 (Nat.mod u 1369)
  let b := row3 (Nat.mod u 81)
  let z := row7 (Nat.mod u 49)
  let a := row2 (Nat.mod u 64)
  bif Nat.beq x 0 || Nat.beq y 0 || Nat.beq (Nat.land x (Nat.land y allStarts)) 0 then some c
  else let w := window u a b z x y
       bif Nat.beq w 0 then some c else walk w a b z x y c

def phases (v : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, e, c =>
    match trial (Nat.mul v (Nat.pow 19 e)) c with
    | none => none
    | some r => phases v n (e+1) r

def axes : List (ℕ × ℕ) :=
  [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(23,1),(29,1),(31,1),(37,1)]

def count : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_,k) :: t => (k+1)*count t

def cofactor : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (p,_) :: t, i => p^(i / count t) * cofactor t (i % count t)

def batch : ℕ → ℕ → ℕ → Bool
  | 0, _, c => Nat.beq c 0
  | n+1, i, c =>
    match phases (cofactor axes i) 36 0 c with
    | none => false
    | some r => batch n (i+1) r

/-! ### Validation of the packed position tables

Checking one step of multiplication by 19^36 suffices to cover all possible
lifts of a residue. At exponent zero the row must accommodate the offset
itself and every window that contains it.
-/

def needsCell (q : ℕ) : Bool := [2,3,7,13,37].contains q

def needs (q j : ℕ) : ℕ :=
  starts j ||| (if needsCell q then 2^(39+j) else 0)

def otherPrimes : List ℕ := [2,3,5,7,11,13,17,23,29,31,37]

def containsBits (y x : ℕ) : Bool := y &&& x == x

theorem containsBits_apply {y x : ℕ} (h : containsBits y x = true)
    {i : ℕ} (hi : x.testBit i = true) : y.testBit i = true := by
  have he : y &&& x = x := beq_iff_eq.mp h
  have hb := congrArg (fun z : ℕ => z.testBit i) he
  simpa only [Nat.testBit_and, hi, Bool.and_true] using hb

def checkRow (q : ℕ) : Bool :=
  let m := modulus q
  decide (38 ≤ m) &&
    (List.range 77).all (fun j => j == 38 || containsBits (row q ((j+m-38)%m)) (needs q j)) &&
    (List.range m).all (fun r => containsBits (row q r) (row q (r * 19^36 % m)))

set_option maxHeartbeats 0 in
theorem rowsValid : otherPrimes.all checkRow = true := by decide +kernel

theorem row_hit {q j i : ℕ} (hq : q ∈ otherPrimes) (hj : j < 77) (hne : j ≠ 38)
    (hi : (needs q j).testBit i = true) (k u : ℕ)
    (he : j ≡ u * 19^(36*k) + 38 [MOD modulus q]) :
    (row q (u % modulus q)).testBit i = true := by
  have hr := List.all_eq_true.mp rowsValid q hq
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq] at hr
  induction k generalizing u with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Nat.mul_one] at he
    have hc := (hr.1.2 j hj).resolve_left hne
    have hm : j + modulus q - 38 ≡ u [MOD modulus q] := by
      apply Nat.ModEq.add_right_cancel' 38
      rw [Nat.sub_add_cancel (by omega), Nat.ModEq, Nat.add_mod_right]
      exact he
    rw [show u % modulus q = _ from hm.symm]
    exact containsBits_apply hc hi
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (36*k) 36, pow_add, ← Nat.mul_assoc] at he
    have hstep := hr.2 (u % modulus q) (Nat.mod_lt _ (by omega))
    rw [Nat.mod_mul_mod] at hstep
    exact containsBits_apply hstep (ih (u * 19^36) he)

theorem starts_iff (j l : ℕ) :
    (starts j).testBit l = true ↔ l < 39 ∧ l ≤ j ∧ j ≤ l+38 := by
  change (((2^39 - 1 : ℕ) &&& (((2^39 - 1 : ℕ) <<< j) >>> 38))).testBit l = true ↔ _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  simp only [Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem cells_iff (s j : ℕ) : (cells s).testBit j = s.testBit (39+j) :=
  Nat.testBit_shiftRight _

theorem needs_window {q j l : ℕ} (hl : l < 39) (hj : l ≤ j) (h : j ≤ l+38) :
    (needs q j).testBit l = true := by
  rw [needs, Nat.testBit_or, (starts_iff j l).mpr ⟨hl,hj,h⟩, Bool.true_or]

theorem needs_cell {q : ℕ} (h : needsCell q = true) (j : ℕ) :
    (needs q j).testBit (39+j) = true := by
  simp [needs, h, Nat.testBit_or]

/-! ### Inverting the rank filters for the pivot 19

The parent reduction uses a table in the forward direction. We certify
the converse on the moduli that occur here, including nonunits and the
sentinel for entries outside the cyclic subgroup.
-/

def moduli : List ℕ :=
  [2,4,8,16,32,64,3,9,27,81,5,25,125,7,49,11,121,13,169,17,289,23,529,29,841,31,961,37,1369]

def validPowers (m : ℕ) : Bool :=
  match cachedTable 19 m with
  | none => false
  | some (_,T,b) =>
    decide (0 < m) && decide (0 < T) && 19^T % m == 1 % m &&
      (List.range m).all fun r =>
        let t := readRank b r
        !(decide (t < T)) || r * 19^((T-t)%T) % m == 1 % m

def shape (q j : ℕ) : Bool :=
  match prepareTest 39 19 q ((j : ℤ)-38) with
  | none => false
  | some t =>
    let g := PreparedTest.factor t
    let m := PreparedTest.modulus t
    let d := j + modulus q - 38
    decide (38 ≤ modulus q) && modulus q == g*m && decide (g ∣ d) &&
      g == q^((j : ℤ)-38).natAbs.factorization q &&
      (d * PreparedTest.deltaInverse t) % modulus q == g % modulus q &&
      decide (m ∈ moduli) &&
      cachedTable 19 m == some (m,PreparedTest.period t,PreparedTest.table t) &&
      (q != 37 || decide (36 ∣ PreparedTest.period t))

set_option maxHeartbeats 0 in
theorem powersValid : moduli.all validPowers = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem shapesValid : otherPrimes.all (fun q =>
    (List.range 77).all (fun j => j == 38 || shape q j)) = true := by decide +kernel

theorem pow_mod {T a r m : ℕ} (ht : 19^T ≡ 1 [MOD m]) (ha : a ≡ r [MOD T]) :
    19^a ≡ 19^r [MOD m] := by
  have hh (e : ℕ) : 19^e ≡ 19^(e%T) [MOD m] := by
    have H := (Nat.ModEq.refl (19^(e%T))).mul (ht.pow (e/T))
    rw [one_pow, Nat.mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at H
    exact H
  refine (hh a).trans ?_
  rw [show a % T = r % T from ha]
  exact (hh r).symm

theorem lift_mul {g m d a b : ℕ} (h : g ∣ d) (he : a ≡ b [MOD m]) :
    d*a ≡ d*b [MOD g*m] := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact (he.mul_left k).mul_left' g

theorem pow_inverse {m T b r a : ℕ} (hm : m ∈ moduli)
    (ht : cachedTable 19 m = some (m,T,b)) (hr : r = r%m)
    (h : readRank b r < T) (ha : a ≡ (T-readRank b r)%T [MOD T]) :
    r * 19^a ≡ 1 [MOD m] := by
  have hp := List.all_eq_true.mp powersValid m hm
  simp only [validPowers, ht, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at hp
  have hm' := Nat.mod_lt r hp.1.1.1
  rw [← hr] at hm'
  exact ((pow_mod hp.1.2 ha).mul_left r).trans ((hp.2 r hm').resolve_left (by simp [h]))

theorem recover {c a j q : ℕ} {t : PreparedTest}
    (hs : shape q j = true) (ht : prepareTest 39 19 q ((j : ℤ)-38) = some t)
    (hc : PreparedTest.factor t ∣ c)
    (hr : (calculateRank c t).2 < (calculateRank c t).1)
    (he : a ≡ (calculateRank c t).2 [MOD (calculateRank c t).1]) :
    j ≡ c*19^a+38 [MOD modulus q] := by
  obtain ⟨g,m,v,T,b⟩ := t
  simp only [shape, ht, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hm,hM⟩,hd⟩,_⟩,hv⟩,hmem⟩,hcache⟩,_⟩ := hs
  let d := j + modulus q - 38
  let r := v * (c/g%m) % m
  have hp : r * 19^a ≡ 1 [MOD m] := by
    change (if readRank b r < T then (T - readRank b r)%T else T) < T at hr
    change a ≡ (if readRank b r < T then (T - readRank b r)%T else T) [MOD T] at he
    split at hr
    · rename_i h
      rw [if_pos h] at he
      exact pow_inverse hmem hcache (Nat.mod_mod _ _).symm h he
    · exact False.elim ((lt_irrefl _) hr)
  have hc' : d*r ≡ c [MOD modulus q] := by
    have hh : r ≡ v*(c/g) [MOD m] := (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_left v)
    have h1 : d*r ≡ d*(v*(c/g)) [MOD modulus q] := hM.symm ▸ lift_mul hd hh
    have h2 : d*v ≡ g [MOD modulus q] := hv
    rw [← Nat.mul_assoc] at h1
    have h3 := h1.trans (h2.mul_right (c/g))
    rwa [Nat.mul_div_cancel' hc] at h3
  have ht' : d*(r*19^a) ≡ d*1 [MOD modulus q] := hM.symm ▸ lift_mul hd hp
  rw [← Nat.mul_assoc, Nat.mul_one] at ht'
  have hf := (ht'.symm.trans (hc'.mul_right (19^a))).add_right 38
  dsimp only [d] at hf
  rw [Nat.sub_add_cancel (by omega), Nat.ModEq, Nat.add_mod_right] at hf
  exact hf

section

open private A325480Modular.divisorChoices_contains_product
  from OMAReductions.R_oeis_a325480_R1_H3_R2

def ordered : List ℕ := [37,31,29,19,17,7,5,13,11,23,3,2]
def others : List ℕ := [37,31,29,17,7,5,13,11,23,3,2]

theorem other_perm : others.Perm otherPrimes := by decide
theorem mem_ordered (q : ℕ) : q ∈ ordered ↔ q = 19 ∨ q ∈ otherPrimes := by
  simp only [ordered, otherPrimes, List.mem_cons, List.not_mem_nil]
  tauto

def put (x : ℕ → ℤ) (p : ℕ) : ℕ × ℤ := (p,x p)
def frame (x : ℕ → ℤ) := ordered.map (put x)
def off (x : ℕ → ℤ) (q : ℕ) := (x 19 - x q + 38).toNat
def exponent (x : ℕ → ℤ) (q : ℕ) := (x 19 - x q).natAbs.factorization q
def coeff (x : ℕ → ℤ) := (others.map fun q => q^exponent x q).prod
def constraints (x : ℕ → ℤ) := others.filterMap fun q => prepareTest 39 19 q (x 19 - x q)

structure Live (x : ℕ → ℤ) : Prop where
  center : x 2 = 0
  pair : PV 39 (frame x)
  present : ∃ a, stateMask 39 (frame x) [] a ≠ 0

variable {x : ℕ → ℤ}

theorem Live.pair' (h : Live x) {p q : ℕ} (hp : p ∈ ordered) (hq : q ∈ ordered)
    (hne : p ≠ q) : x p ≠ x q ∧ (x p-x q).natAbs < 39 := by
  let R := fun p q : ℕ => x p ≠ x q ∧ (x p - x q).natAbs < 39
  have hh : ordered.Pairwise R := List.pairwise_map.mp h.pair
  have : Std.Symm R := ⟨by intro a b; unfold R; omega⟩
  exact hh.forall hp hq hne

theorem Live.offset (h : Live x) {q : ℕ} (hq : q ∈ otherPrimes) :
    off x q < 77 ∧ off x q ≠ 38 ∧ ((off x q : ℤ)-38) = x 19 - x q := by
  have hn : 19 ≠ q := by
    rintro rfl
    exact (by decide : 19 ∉ otherPrimes) hq
  have hd := h.pair' (by decide : 19 ∈ ordered) ((mem_ordered q).mpr (Or.inr hq)) hn
  unfold off
  omega

theorem Live.common (h : Live x) :
    ∃ l : ℕ, l < 39 ∧ ∀ q ∈ otherPrimes, l ≤ off x q ∧ off x q ≤ l+38 := by
  let S := otherPrimes.toFinset.image (off x)
  have he : S.Nonempty := ⟨off x 2, Finset.mem_image.mpr
    ⟨2,List.mem_toFinset.mpr (by decide),rfl⟩⟩
  obtain ⟨p,hp,hp'⟩ := Finset.mem_image.mp (S.min'_mem he)
  have hp0 := List.mem_toFinset.mp hp
  refine ⟨min (off x p) 38, by omega, fun q hq => ?_⟩
  have hm := S.min'_le (off x q) (Finset.mem_image.mpr ⟨q,List.mem_toFinset.mpr hq,rfl⟩)
  have h1 := h.offset hp0
  have h2 := h.offset hq
  by_cases hn : p = q
  · subst p; omega
  · have := h.pair' ((mem_ordered p).mpr (.inr hp0)) ((mem_ordered q).mpr (.inr hq)) hn
    omega

theorem Live.survives (h : Live x) : (checkedRanks (coeff x) [] (constraints x)).isSome := by
  obtain ⟨a, ha⟩ := h.present
  by_contra he
  have hd : deadAt 39 (frame x) [] (19,x 19) = true := by
    change ([(1 : ℕ)].all fun u => (checkedRanks (coeff x * u) [] (constraints x)).isNone) = true
    cases hq : checkedRanks (coeff x) [] (constraints x) <;> simp_all
  exact ha (stateMask_dead (by simp [frame, ordered, put]) hd a)

theorem index_of_mem : ∀ (ps : List (ℕ × ℕ)) (v : ℕ),
    v ∈ A325480Modular.divisorChoices ps → ∃ i < count ps, cofactor ps i = v
  | [], v, hv => by
    simp [A325480Modular.divisorChoices] at hv
    exact ⟨0, by decide, hv.symm⟩
  | (p,k)::ps, v, hv => by
    simp only [A325480Modular.divisorChoices, List.mem_flatMap, List.mem_range, List.mem_map] at hv
    obtain ⟨j,hj,d,hd,rfl⟩ := hv
    obtain ⟨i,hi,rfl⟩ := index_of_mem ps d hd
    refine ⟨i + count ps*j, ?_, ?_⟩
    · rw [count, Nat.mul_comm (k+1)]
      have := Nat.mul_le_mul_left (count ps) hj
      rw [Nat.mul_succ] at this
      omega
    · rw [cofactor, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem Live.index (h : Live x) : ∃ i < 18432, cofactor axes i = coeff x := by
  have he (q : ℕ) (hq : q ∈ others) : exponent x q ≤ Nat.log q 38 := by
    have hu := h.offset (other_perm.mem_iff.mp hq)
    have hn : (x 19-x q).natAbs ≠ 0 := by omega
    have hb : (x 19-x q).natAbs ≤ 38 := by omega
    unfold exponent
    by_cases hq' : q.Prime
    · exact Nat.le_log_of_pow_le hq'.one_lt ((Nat.ordProj_le q hn).trans hb)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq']; exact Nat.zero_le _
  have hv := A325480Modular.divisorChoices_contains_product others (exponent x) (fun q => Nat.log q 38) he
  have hp : (others.map fun q => (q,Nat.log q 38)).Perm axes :=
    other_perm.map (fun q => (q,Nat.log q 38))
  exact index_of_mem axes _ (dc_perm hp _ hv)

theorem Live.test (h : Live x) {q : ℕ} (hq : q ∈ otherPrimes) :
    ∃ t ∈ constraints x, prepareTest 39 19 q ((off x q : ℤ)-38) = some t ∧
      shape q (off x q) = true ∧ PreparedTest.factor t ∣ coeff x ∧
      (q = 37 → 36 ∣ PreparedTest.period t) := by
  obtain ⟨hj,hne,hj'⟩ := h.offset hq
  have hh := List.all_eq_true.mp (List.all_eq_true.mp shapesValid q hq) _ (List.mem_range.mpr hj)
  have hs : shape q (off x q) := (Bool.or_eq_true _ _ |>.mp hh).resolve_left (by simp [hne])
  have hs' := hs
  unfold shape at hs'
  split at hs'
  · contradiction
  · rename_i t ht
    refine ⟨t, List.mem_filterMap.mpr ⟨q,other_perm.mem_iff.mpr hq, by rwa [← hj']⟩,ht,hs,?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hs'
    refine ⟨?_,fun hq' => hs'.2.resolve_left (by simp [hq'])⟩
    rw [hs'.1.1.1.1.2,hj']
    exact List.dvd_prod (List.mem_map.mpr ⟨q,other_perm.mem_iff.mpr hq,rfl⟩)

/-- We only need one exponent modulo 36. The period recorded at 37
is a multiple of 36, so pairwise compatibility suffices. -/
theorem Live.phase (h : Live x) :
    ∃ e < 36, ∀ q ∈ otherPrimes, ∃ k : ℕ,
      off x q ≡ coeff x * 19^e * 19^(36*k) + 38 [MOD modulus q] := by
  obtain ⟨t0,ht0,_,_,_,hT⟩ := h.test (q := 37) (by decide)
  let r := calculateRank (coeff x)
  let e := (r t0).2 % 36
  have hd : 36 ∣ (r t0).1 := hT rfl
  refine ⟨e, Nat.mod_lt _ (by decide), fun q hq => ?_⟩
  obtain ⟨t,ht,hprep,hs,hdiv,_⟩ := h.test hq
  obtain ⟨hb,hp⟩ := (cr_some (coeff x) (constraints x) []).mp h.survives
  have hg : (r t).2 ≡ (r t0).2 [MOD (r t).1.gcd (r t0).1] := by
    apply List.Pairwise.forall_of_forall_of_flip (R := fun u v =>
      (r u).2 ≡ (r v).2 [MOD (r u).1.gcd (r v).1]) _ _ _ ht ht0
    · exact fun _ _ => Nat.ModEq.refl _
    · apply hp.imp
      intro u v huv
      rw [Nat.gcd_comm]
      exact Eq.symm huv
    · exact hp
  have hc : (r t).2 ≡ e [MOD (r t).1.gcd 36] :=
    (hg.of_dvd (Nat.gcd_dvd_gcd_of_dvd_right _ hd)).trans
      ((Nat.mod_modEq _ 36).symm.of_dvd (Nat.gcd_dvd_right _ _))
  obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder' hc
  have he : a % 36 = e := ha'.trans (Nat.mod_eq_of_lt (by unfold e; omega))
  have hr := recover hs hprep hdiv (hb t ht).1 ha
  refine ⟨a/36, ?_⟩
  rw [Nat.mul_assoc, ← pow_add, ← he, Nat.mod_add_div]
  exact hr

end

open private setAnchor orbitStep visibleCofactor visibleTests A325480Modular.period
  from OMAReductions.R_oeis_a325480_R1_H3_R2

/-! ### The two leaves where ranks alone are insufficient

The first pivot permits only residue 2 modulo 47. The next pivot removes it.
In particular, this works for every mask that could enter the final level.
-/

def onlyTwo (T c : ℕ) (ranks : List (ℕ × ℕ)) (w : ℕ × ℕ) : Bool :=
  !(ranks.all fun (t,r) => w.1 % T.gcd t == r % T.gcd t) ||
    ((((w.2*(c%47) : ℕ) : ℤ)-6) % 47).toNat == 2

def firstPeriod : ℕ :=
  match cachedTable 37 47 with
  | some (_,t,_) => t
  | none => A325480Modular.period 37 47

def permitted (L : List (ℕ × ℤ)) : Bool :=
  let c := visibleCofactor L (37,6)*1
  match checkedRanks c [] (visibleTests 39 L (37,6)) with
  | none => true
  | some ranks =>
    ((List.range firstPeriod).map (fun e => (e, 37^e % 47))).all (onlyTwo firstPeriod c ranks)

theorem orbit_bound (T c a : ℕ) (ranks : List (ℕ × ℕ)) (l : List (ℕ × ℕ)) (s : ℕ)
    (hs : s = 0 ∨ s = 4) (h : l.all (onlyTwo T c ranks)) :
    let v := l.foldl (orbitStep T a c 6 ranks) s
    v = 0 ∨ v = 4 := by
  induction l generalizing s with
  | nil => exact hs
  | cons w l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    apply ih _ _ h.2
    unfold orbitStep
    dsimp only
    split
    · rename_i htest
      have hh := (Bool.and_eq_true _ _ |>.mp htest).2
      have hr := h.1
      unfold onlyTwo at hr
      rw [hh, Bool.not_true, Bool.false_or, beq_iff_eq] at hr
      rw [hr]
      rcases hs with rfl | rfl <;> right <;> decide
    · exact hs

theorem first_bound {L : List (ℕ × ℤ)} (h : permitted L) (a : ℕ) :
    let s := candidateMask 39 L (37,6) [1] a
    s = 0 ∨ s = 4 := by
  let c := visibleCofactor L (37,6) * 1
  let rs := checkedRanks c [] (visibleTests 39 L (37,6))
  let orbit := (List.range firstPeriod).map (fun e => (e, 37^e % 47))
  change let s := if 0 = a then 0 else
          match rs with
          | none => 0
          | some ranks => orbit.foldl (orbitStep firstPeriod a c 6 ranks) 0
         s = 0 ∨ s = 4
  change (match rs with
    | none => true
    | some ranks => orbit.all (onlyTwo firstPeriod c ranks)) = true at h
  by_cases ha : 0 = a
  · simp [ha]
  · rw [if_neg ha]
    cases hr : rs with
    | none => exact Or.inl rfl
    | some ranks =>
      rw [hr] at h
      exact orbit_bound firstPeriod c a ranks orbit 0 (Or.inl rfl) h

def special (j : ℤ) : List (ℕ × ℤ) :=
  [(37,6),(31,-16),(29,10),(19,j),(17,-2),(7,-22),(5,-12),(13,-5),(11,-28),(23,-6),(3,-26),(2,0)]

def applyPivot (L : List (ℕ × ℤ)) (a : ℕ) (p : ℕ × ℤ) :=
  if a = 0 then 0 else candidateMask 39 L p (remainingChoices 39 L p.2 []) a

def specialCheck (j : ℤ) : Bool :=
  permitted (special j) && (special j).tail.foldl (applyPivot (special j)) 4 == 0

set_option maxHeartbeats 0 in
theorem specialData : specialCheck (-18) && specialCheck 1 := by decide +kernel

theorem tail_zero (L l : List (ℕ × ℤ)) : l.foldl (applyPivot L) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p t ih => exact ih

theorem mask_eq (L : List (ℕ × ℤ)) (a : ℕ) :
    stateMask 39 L [] a = L.foldl (applyPivot L) a := rfl

theorem step_eq (L : List (ℕ × ℤ)) (a : ℕ) :
    applyPivot L a (37,6) = if a = 0 then 0 else candidateMask 39 L (37,6) [1] a := by
  unfold applyPivot
  have he : remainingChoices 39 L 6 [] = [1] := by
    unfold remainingChoices
    rfl
  rw [he]

theorem head_eq (L : List (ℕ × ℤ)) (a : ℕ) :
    stateMask 39 ((37,6)::L) [] a =
    L.foldl (applyPivot ((37,6)::L))
      (if a = 0 then 0 else candidateMask 39 ((37,6)::L) (37,6) [1] a) := by
  rw [mask_eq, List.foldl_cons, step_eq]

theorem special_zero {j : ℤ} (h : specialCheck j) (a : ℕ) : stateMask 39 (special j) [] a = 0 := by
  obtain ⟨hp, ht⟩ := Bool.and_eq_true _ _ |>.mp h
  unfold special at hp ht ⊢
  rw [List.tail_cons] at ht
  rw [head_eq]
  split
  · exact tail_zero _ _
  · rcases first_bound hp a with h0 | h4
    · rw [h0]; exact tail_zero _ _
    · rw [h4]; exact beq_iff_eq.mp ht

section

/-! ### Soundness of the remaining branches -/

def Fits (x : ℕ → ℤ) (st : List (ℕ × ℕ)) : Prop :=
  ∀ a ∈ st, x a.1 = dec 39 a.2

def Complete (u : List ℕ) (st : List (ℕ × ℕ)) : Prop :=
  (u.reverse ++ st.map Prod.fst).Perm ordered

variable {x : ℕ → ℤ} {st : List (ℕ × ℕ)} {ps : List ℕ}

theorem dead_impossible (h : Live x) (hf : Fits x st) (hc : Complete ps st) {k : ℕ}
    (hd : fdeadIdx 39 st ps k = true) : False := by
  rw [fdeadIdx_eq, deadIdx] at hd
  split at hd
  · rename_i pv hk
    have hm := List.mem_of_getElem? hk
    let T := ps.map (put x)
    let S := st.map (decS 39)
    have hperm : (T.reverse ++ S).Perm (frame x) := by
      have hh := List.Perm.map (put x) hc
      rw [List.map_append, List.map_reverse, List.map_map] at hh
      have he : st.map (put x ∘ Prod.fst) = S := by
        apply List.map_congr_left
        intro a ha
        simp [put,decS,hf a ha]
      rwa [he] at hh
    have hPV : PV 39 (T.reverse ++ S) :=
      (hperm.pairwise_iff (by intro a b hab; exact ⟨Ne.symm hab.1,by omega⟩)).mpr h.pair
    have he : T.map Prod.fst = ps := by simp [T, Function.comp_def, put]
    have hdead := dead_ext T S hm (by rw [he]; exact hd) hPV
    have hpv : pv ∈ frame x := hperm.mem_iff.mp (List.mem_append_right _ hm)
    obtain ⟨a,ha⟩ := h.present
    exact ha (stateMask_dead hpv (dead_perm_state hperm hdead) a)
  · contradiction

theorem end_impossible (h : Live x) (hf : Fits x st)
    (hs : st = lastLayout 20 ∨ st = lastLayout 39) : False := by
  obtain ⟨a,ha⟩ := h.present
  obtain ⟨hs1,hs2⟩ := Bool.and_eq_true _ _ |>.mp specialData
  apply ha
  rcases hs with rfl | rfl
  · simp only [Fits, lastLayout, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true] at hf
    have he : frame x = special (-18) := by
      simp only [frame, ordered, List.map_cons, List.map_nil, put, special, hf]; rfl
    rw [he]; exact special_zero hs1 a
  · simp only [Fits, lastLayout, List.forall_mem_cons, List.not_mem_nil,
      false_implies, forall_const, and_true] at hf
    have he : frame x = special 1 := by
      simp only [frame, ordered, List.map_cons, List.map_nil, put, special, hf]; rfl
    rw [he]; exact special_zero hs2 a

theorem children_checked {p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {n i c c' : ℕ}
    (hc : children p f st n i c = some c') {j : ℕ} (h1 : i ≤ j) (h2 : j < i+n)
    (hv : fvalid 39 j st) : ∃ d r, f ((p,j)::st) d = some r := by
  induction n generalizing i c with
  | zero => omega
  | succ n ih =>
    rw [children] at hc
    cases hb : fvalid 39 i st with
    | true =>
      rw [hb, cond_true] at hc
      split at hc
      · contradiction
      · rename_i r hr
        by_cases he : j = i
        · exact ⟨c,r,he.symm ▸ hr⟩
        · exact ih hc (by omega) (by omega)
    | false =>
      rw [hb, cond_false] at hc
      have hn : i ≠ j := by rintro rfl; rw [hb] at hv; contradiction
      exact ih hc (by omega) (by omega)

theorem position (h : Live x) (p : ℕ) (hp : p ∈ ordered) :
    ∃ j < 77, x p = dec 39 j := by
  by_cases hn : p = 2
  · exact ⟨38,by decide,by rw [hn,h.center]; rfl⟩
  have hh := h.pair' hp (by decide : 2 ∈ ordered) hn
  rw [h.center] at hh
  exact ⟨(x p+38).toNat,by omega,by unfold dec; omega⟩

theorem branch_checked (h : Live x) (ps : List ℕ) (st : List (ℕ × ℕ)) (hf : Fits x st)
    (hc : Complete ps st) (c c' : ℕ) (hb : branch ps st c = some c') : False := by
  induction ps generalizing st c c' with
  | nil =>
    rw [branch] at hb
    cases hk : Nat.beq (Nat.mod c 16) 0 <;> rw [hk] at hb
    · rw [cond_false] at hb
      cases hd : fdeadIdx 39 st [] (Nat.sub (Nat.mod c 16) 1) with
      | false => rw [hd,cond_false] at hb; contradiction
      | true => exact dead_impossible h hf hc hd
    · rw [cond_true] at hb
      split at hb
      · exact end_impossible h hf (by assumption)
      · contradiction
  | cons p ps ih =>
    rw [branch] at hb
    cases hk : Nat.beq (Nat.mod c 16) 0 <;> rw [hk] at hb
    · rw [cond_false] at hb
      cases hd : fdeadIdx 39 st (p::ps) (Nat.sub (Nat.mod c 16) 1) with
      | false => rw [hd,cond_false] at hb; contradiction
      | true => exact dead_impossible h hf hc hd
    rw [cond_true] at hb
    have hc' : (ps.reverse ++ p :: st.map Prod.fst).Perm ordered := by
      simpa only [Complete,List.reverse_cons,List.append_assoc,List.singleton_append] using hc
    have hp := hc'.mem_iff.mp (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨j,hj,hx⟩ := position h p hp
    have hn : p ∉ st.map Prod.fst := by
      have ht := hc'.nodup_iff.mpr (by decide : ordered.Nodup)
      exact (List.nodup_cons.mp (List.nodup_append.mp ht).2.1).1
    have hv : fvalid 39 j st := by
      rw [fvalid_eq, valid_iff]
      intro a ha
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp ha
      have hm := List.mem_map_of_mem (f := Prod.fst) hb'
      have hq := hc'.mem_iff.mp (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      have hu := h.pair' hp hq (by rintro he; rw [he] at hn; contradiction)
      rw [hx,hf b hb'] at hu
      exact hu
    obtain ⟨d,r,he⟩ := children_checked hb (Nat.zero_le j) hj hv
    refine ih ((p,j)::st) ?_ hc' d r he
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hx
    · exact hf a ha

end

section

/-! ### Every live layout is visited -/

variable {x : ℕ → ℤ}

theorem bit_nonzero {m j : ℕ} (ht : m.testBit j) : m ≠ 0 := by
  rintro rfl
  simp at ht

theorem visits_checked {f : ℕ → ℕ → Option ℕ} {n m c c' j : ℕ}
    (hv : visits f n m c = some c') (hj : m.testBit j) : ∃ d r, f j d = some r := by
  induction n generalizing m c with
  | zero =>
    rw [visits, nbeq, decide_eq_false (bit_nonzero hj), cond_false] at hv
    contradiction
  | succ n ih =>
    rw [visits, nbeq, decide_eq_false (bit_nonzero hj), cond_false] at hv
    split at hv
    · contradiction
    · rename_i r hr
      by_cases he : j = m.log2
      · exact ⟨c,r,he.symm ▸ hr⟩
      have hl : j < m.log2 := by
        by_contra hn
        have hlt : m < 2^j := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt] at hj
        contradiction
      apply ih hv
      change (m % 2^m.log2).testBit j = true
      rw [Nat.testBit_mod_two_pow, decide_eq_true hl, Bool.true_and]; exact hj

theorem Live.shift (h : Live x) {q : ℕ} (hq : q ∈ otherPrimes) :
    x q = dec 39 (off x 2 + 38 - off x q) := by
  obtain ⟨j,hj,hj'⟩ := position h q ((mem_ordered q).mpr (.inr hq))
  have h1 := (h.offset hq).2.2
  have h2 := (h.offset (q := 2) (by decide)).2.2
  have h0 := h.center
  unfold dec at *
  omega

theorem Live.distinct (h : Live x) {p q : ℕ} (hp : p ∈ otherPrimes) (hq : q ∈ otherPrimes)
    (hne : p ≠ q) : off x p ≠ off x q := by
  have hn := (h.pair' ((mem_ordered p).mpr (.inr hp)) ((mem_ordered q).mpr (.inr hq)) hne).1
  have h1 := (h.offset hp).2.2
  have h2 := (h.offset hq).2.2
  omega

theorem Live.no_clash (h : Live x) :
    clash (off x 2) (off x 3) (off x 7) (off x 13) (off x 37) = false := by
  simp only [clash,nbeq,Bool.or_eq_false_iff,decide_eq_false_iff_not]
  repeat' first | apply And.intro | exact h.distinct (by decide) (by decide) (by decide)

theorem Live.fits (h : Live x) :
    Fits x (core (off x 2) (off x 3) (off x 7) (off x 13) (off x 37)) := by
  have hh : x 19 = dec 39 (off x 2) := by
    have := (h.offset (q := 2) (by decide)).2.2
    have := h.center
    unfold dec; omega
  simp only [Fits, core, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨hh,h.shift (by decide),h.shift (by decide),h.shift (by decide),h.shift (by decide),
    by rw [h.center]; rfl⟩

theorem complete_core (a b z x y : ℕ) : Complete tailPrimes (core a b z x y) :=
  by change ([31,29,23,17,11,5,19,37,13,7,3,2] : List ℕ).Perm ordered; decide

def field (u q : ℕ) := row q (u % modulus q)

def compatible (x : ℕ → ℤ) (u : ℕ) : Prop :=
  ∀ q ∈ otherPrimes, ∃ k : ℕ, off x q ≡ u * 19^(36*k) + 38 [MOD modulus q]

theorem hit {u q : ℕ} (h : Live x) (hu : compatible x u)
    (hq : q ∈ otherPrimes) (hn : needsCell q) :
    (cells (field u q)).testBit (off x q) := by
  obtain ⟨k,hk⟩ := hu q hq
  obtain ⟨hj,hne,_⟩ := h.offset hq
  rw [cells_iff]
  exact row_hit hq hj hne (needs_cell hn _) k u hk

theorem trial_impossible {u c c' : ℕ} (h : Live x) (hu : compatible x u)
    (ht : trial u c = some c') : False := by
  obtain ⟨l,hl,hr⟩ := h.common
  have hs (q : ℕ) (hq : q ∈ otherPrimes) : (starts (off x q)).testBit l :=
    (starts_iff _ _).mpr ⟨hl,hr q hq⟩
  have hq (q : ℕ) (hq : q ∈ otherPrimes) : (field u q).testBit l := by
    obtain ⟨k,hk⟩ := hu q hq
    have hd := hr q hq
    exact row_hit hq (h.offset hq).1 (h.offset hq).2.1 (needs_window hl hd.1 hd.2) k u hk
  let a := field u 2
  let b := field u 3
  let z := field u 7
  let v := field u 13
  let y := field u 37
  let w := window u a b z v y
  have ha : allStarts.testBit l := by
    change (2^39-1 : ℕ).testBit l = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hl
  have hw : w.testBit l := by
    change (allStarts &&& v &&& y &&& field u 31 &&& field u 29 &&& field u 23 &&&
      field u 17 &&& field u 11 &&& field u 5 &&& b &&& z &&& a).testBit l = true
    simp only [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hq 13 (by decide)⟩,hq 37 (by decide)⟩,hq 31 (by decide)⟩,
      hq 29 (by decide)⟩,hq 23 (by decide)⟩,hq 17 (by decide)⟩,hq 11 (by decide)⟩,
      hq 5 (by decide)⟩,hq 3 (by decide)⟩,hq 7 (by decide)⟩,hq 2 (by decide)⟩
  have hv : v.testBit l := hq 13 (by decide)
  have hy : y.testBit l := hq 37 (by decide)
  have hb : (v &&& (y &&& allStarts)).testBit l := by simp [Nat.testBit_and,hv,hy,ha]
  change (bif Nat.beq v 0 || Nat.beq y 0 || Nat.beq (v &&& (y &&& allStarts)) 0 then some c
    else bif Nat.beq w 0 then some c else walk w a b z v y c) = some c' at ht
  simp only [nbeq,decide_eq_false (bit_nonzero hv),decide_eq_false (bit_nonzero hy),
    decide_eq_false (bit_nonzero hb),decide_eq_false (bit_nonzero hw),Bool.false_or,cond_false] at ht
  unfold walk at ht
  obtain ⟨_,_,h2⟩ := visits_checked ht (hit (q := 2) h hu (by decide) (by decide))
  obtain ⟨_,_,h3⟩ := visits_checked h2 (hit (q := 3) h hu (by decide) (by decide))
  obtain ⟨_,_,h7⟩ := visits_checked h3 (hit (q := 7) h hu (by decide) (by decide))
  obtain ⟨_,_,h13⟩ := visits_checked h7 (hit (q := 13) h hu (by decide) (by decide))
  obtain ⟨d,r,h37⟩ := visits_checked h13 (hit (q := 37) h hu (by decide) (by decide))
  have hmask : (w &&& starts (off x 2) &&& starts (off x 3) &&& starts (off x 7) &&&
      starts (off x 13) &&& starts (off x 37)).testBit l := by
    simp only [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hw,hs 2 (by decide)⟩,hs 3 (by decide)⟩,hs 7 (by decide)⟩,
      hs 13 (by decide)⟩,hs 37 (by decide)⟩
  rw [tryCore,nbeq,decide_eq_false (bit_nonzero hmask),h.no_clash,Bool.false_or,cond_false] at h37
  exact branch_checked h _ _ h.fits (complete_core ..) d r h37

end

/-! ### Joining adjacent certificates -/

theorem phases_reach {v n e c r : ℕ} (hp : phases v n e c = some r)
    {j : ℕ} (hl : e ≤ j) (hu : j < e+n) : ∃ a b, trial (v*19^j) a = some b := by
  induction n generalizing e c with
  | zero => omega
  | succ n ih =>
    rw [phases] at hp
    split at hp
    · contradiction
    · rename_i d hd
      by_cases he : j = e
      · subst j; exact ⟨c,d,hd⟩
      · exact ih hp (by omega) (by omega)

def Covered (i j : ℕ) : Prop :=
  ∀ x, Live x → ∀ k, i ≤ k → k < j → cofactor axes k ≠ coeff x

theorem Covered.of {n i c : ℕ} (hb : batch n i c = true) : Covered i (i+n) := by
  induction n generalizing i c with
  | zero =>
    intro x h k hk hu
    omega
  | succ n ih =>
    rw [batch] at hb
    split at hb
    · contradiction
    · rename_i r hr
      intro x h k hk hu he
      by_cases hn : k = i
      · subst k
        obtain ⟨e,hl,hphase⟩ := h.phase
        obtain ⟨a,b,ht⟩ := phases_reach hr (Nat.zero_le e) hl
        rw [he] at ht
        exact trial_impossible h hphase ht
      · exact ih hb x h k (by omega) (by omega) he

theorem Covered.join {i j k : ℕ} (a : Covered i j) (b : Covered j k) : Covered i k := by
  intro x h n h1 h2
  by_cases hn : n < j
  · exact a x h n h1 hn
  · exact b x h n (Nat.le_of_not_lt hn) h2

theorem realize : ∀ L : List (ℕ × ℤ), (L.map Prod.fst).Nodup →
    ∃ x : ℕ → ℤ, ∀ a ∈ L, x a.1 = a.2
  | [], _ => ⟨fun _ => 0, by simp⟩
  | (p,y)::L, hn => by
    obtain ⟨hp,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨x,hx⟩ := realize L ht
    refine ⟨fun q => if q = p then y else x q, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · have hne : a.1 ≠ p := fun he => hp (List.mem_map.mpr ⟨a,ha,he⟩)
      exact (if_neg hne).trans (hx a ha)

theorem final_mask (hc : Covered 0 18432) (L : List (ℕ × ℤ)) (ho : L.map Prod.fst = ordered)
    (hp : PV 39 L) (h2 : (2,0) ∈ L) (a : ℕ) : stateMask 39 L [] a = 0 := by
  obtain ⟨x,hx⟩ := realize L (by rw [ho]; decide)
  have he : frame x = L := by
    unfold frame
    rw [← ho,List.map_map]
    trans L.map id
    · exact List.map_congr_left (fun b hb => by simp [put,hx b hb])
    · simp
  by_contra hn
  have hh : Live x := ⟨hx _ h2,by rwa [he],a,by rwa [he]⟩
  obtain ⟨i,hi,he'⟩ := hh.index
  exact hc x hh i (Nat.zero_le _) hi he'

theorem finish (hc : Covered 0 18432) (rem : List ℕ) (S : List (ℕ × ℤ))
    (ho : rem.reverse ++ S.map Prod.fst = ordered) (hp : PV 39 S)
    (h2 : (2,0) ∈ S) : Done 39 rem S := by
  induction rem generalizing S with
  | nil => exact fun a => Or.inl (final_mask hc S ho hp h2 a)
  | cons p rem ih =>
    intro a
    refine Or.inr (expand_sound (fun x _ hx => ih ((p,x)::S) ?_ (PV_cons hp hx) ?_) _)
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons] using ho
    · exact List.mem_cons_of_mem _ h2

theorem all_seeds (hc : Covered 0 18432) : OMA.R_oeis_a325480_R1_H3_R2.H4 := by
  intro i hi
  unfold checkOwnerSeed ownerSeed
  by_cases hz : (i : ℤ)-((39-1 : ℕ) : ℤ) = 0
  · simp only [hz, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hz, if_false]
    have hp : PV 39 (seedSt 39 i) := by
      unfold PV seedSt
      refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨hz,by simp only; omega⟩
    have hr : ownerRemainder 39 = 23 :: [11,13,5,7,17,19,29,31,37] := by decide
    rw [hr, expand_sound (fun x _ hx => ?_)]
    · rfl
    · exact finish hc _ _ rfl (PV_cons hp hx) (by simp)

/-! ### Width-39 certificates

Each batch checks all 36 phases for an adjacent interval of cofactors.
The certificate is read from the least significant digit. The size of
each batch varies with the number of branches that survive the window test.
The abbreviations are checked separately to limit peak memory.
-/

set_option maxHeartbeats 0 in
abbrev t0 : batch 1 0 0x44332222555655525555533322222555555555565555555155555555555556504 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1 : batch 7 1 0x44464443556544222444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8 : batch 8 8 0x222226622462464222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16 : batch 1 16 0x444434336555444555555555363333531151131133533336335333353044445453355555464444444414114111174444444744444440333353335333133153333555554644444444474444441174444447444474777277770333333532227262270 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17 : batch 23 17 0x226466444426236535226666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t40 : batch 27 40 0x2255343642625554332422423262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t67 : batch 17 67 0x2222222244462444452223224455444464 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t84 : batch 12 84 0x2442624446444445 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t96 : batch 4 96 0x22226622522232244464562 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t100 : batch 16 100 0x2233565654534422343432246535333333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t116 : batch 12 116 0x262565464363262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t128 : batch 1 128 0x564456565332222555444224364442325533552444542442224622622222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t129 : batch 7 129 0x26236322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t136 : batch 1 136 0x4642236326425556652553533262332235236 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t137 : batch 27 137 0x352362222244263354444444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t164 : batch 28 164 0x222336624546444445555525544 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t192 : batch 2 192 0x36333222224364252242222233622333222264 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t194 : batch 6 194 0x333222233365222434444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t200 : batch 13 200 0x443634445454264462446644222422222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t213 : batch 19 213 0x4433535234363436322244553532363 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t232 : batch 14 232 0x22223266324642222222222263465555 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t246 : batch 14 246 0x62624444643432323333322235333333363 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t260 : batch 16 260 0x2255563442236366362344433255562 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t276 : batch 12 276 0x33425566552662 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t288 : batch 8 288 0x2622464245442266563444264653224244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t296 : batch 24 296 0x554442222255252233363326245 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t320 : batch 4 320 0x2662244444543463444262555544455423 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t324 : batch 11 324 0x6533363363533536555555553454656644 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t335 : batch 19 335 0x44655544645555525555224442222224 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t354 : batch 14 354 0x255426264444343556544422444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t368 : batch 16 368 0x3436343266236444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t384 : batch 4 384 0x2225556552555442232332 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t388 : batch 8 388 0x5522256555635526344435326422224644 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t396 : batch 20 396 0x2623535222225556553262333633 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t416 : batch 8 416 0x264233334444444452242244426446452 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t424 : batch 24 424 0x46452522364523344444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t448 : batch 16 448 0x555543356522226222226236344465563563 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t464 : batch 16 464 0x6244343265224454535365 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t480 : batch 8 480 0x22222242224555553444462624446452 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t488 : batch 24 488 0x5454444424255653643422225222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t512 : batch 1 512 0x522222455555555551777777777771711711117777779994953592113915999159519155353995049491991199191999122322221132122921292121232222204498893077778811171181111111137778799994955359211391599915951915535595049491991199191999122532222113212292129212123222204498830707777777605511511115511555555555044 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t513 : batch 56 513 0x56233326363226535 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t569 : batch 41 569 0x544224262422222334546222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t610 : batch 62 610 0x64462464464 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t672 : batch 40 672 0x422222223422636222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t712 : batch 30 712 0x46422222222264336632222226633 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t742 : batch 34 742 0x6222422444222433343335 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t776 : batch 22 776 0x33333333333344424244444434344264 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t798 : batch 6 798 0x46233465452232333462444445 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t804 : batch 31 804 0x5553443554542222266564665 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t835 : batch 29 835 0x4424242222622624444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t864 : batch 8 864 0x36323322263444442633342236235526344444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t872 : batch 24 872 0x44444444444444444444226622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t896 : batch 8 896 0x5555225562444634422444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t904 : batch 8 904 0x44444554442242244426422252444343644 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t912 : batch 20 912 0x34644456536422222422223322362233 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t932 : batch 22 932 0x62263262646234325634444344555 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t954 : batch 6 954 0x0 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t960 : batch 1 960 0x226552655222332222336623322234343322262655265553365353662 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t961 : batch 7 961 0x6446455 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t968 : batch 2 968 0x2634565222246245653655262255225356 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t970 : batch 22 970 0x2235656252565355633434233 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t992 : batch 8 992 0x3624463663336342222244422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1000 : batch 10 1000 0x362236332233544555345555434565 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1010 : batch 14 1010 0x444444444444444444442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1024 : batch 1 1024 0x352552556626562235365222226666225633353635225556665633 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1025 : batch 7 1025 0x0 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1032 : batch 1 1032 0x6532222234445625255422244424255255554443446444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1033 : batch 23 1033 0x55533333333333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1056 : batch 8 1056 0x35323563226233326322233363343463222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1064 : batch 14 1064 0x236333552366322535635526444664264 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1078 : batch 10 1078 0x0 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1088 : batch 1 1088 0x6522224444653622323434444422552565462444444422352364 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1089 : batch 7 1089 0x0 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1096 : batch 1 1096 0x2225553224565353553353545566555653545654 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1097 : batch 23 1097 0x522222544333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1120 : batch 6 1120 0x464446454544426244464334443634446434344222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1126 : batch 12 1126 0x22222222225225655544644426444555 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1138 : batch 16 1138 0x4444444442333352 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1154 : batch 30 1154 0x42222444445545522444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1184 : batch 12 1184 0x5666364444445364542262564522222222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1196 : batch 20 1196 0x262333632362332233 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1216 : batch 10 1216 0x33663322236233222662626664422222644 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1226 : batch 22 1226 0x56226562262222635522235555 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1248 : batch 1 1248 0x2624464445454532265552642233446454446444555232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1249 : batch 7 1249 0x2464442642623355442244654444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1256 : batch 22 1256 0x3222355533555224443365344433535444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1278 : batch 34 1278 0x6363 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1312 : batch 33 1312 0x44433344634442332234442334463 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1345 : batch 31 1345 0x22262242644262442335622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1376 : batch 4 1376 0x444454222652244456544222262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1380 : batch 28 1380 0x226363222555535653 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1408 : batch 37 1408 0x34643434643433363332223233 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1445 : batch 25 1445 0x626262222234222223333422262333222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1470 : batch 6 1470 0x222222223333466524643422222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1476 : batch 47 1476 0x22255535365246644222264 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1523 : batch 13 1523 0x62664464 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1536 : batch 1 1536 0x222252555542464465365663323222546462662362222252555545464444344414141114141114111144444440333333333331333131113444444444444141414111411124444444424011333333332322044444444744445555555571555511711551555775555501147411711411447444455555555771555511711551555775555044024 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1537 : batch 35 1537 0x22244422244433333424666666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1572 : batch 12 1572 0x2326332222264443646633642222244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1584 : batch 16 1584 0x22444422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1600 : batch 1 1600 0x2226323336224642456562222434622222222323333262444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1601 : batch 7 1601 0x4444444444444444444455 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1608 : batch 1 1608 0x555222322645555222353555635555555225622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1609 : batch 15 1609 0x223235662222266 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1624 : batch 8 1624 0x565363452432622224544336335442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1632 : batch 32 1632 0x262446622244466634466 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1664 : batch 1 1664 0x5533356542255222222522462465555262332522442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1665 : batch 7 1665 0x442622264223433 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1672 : batch 21 1672 0x444444262222622622226446265262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1693 : batch 11 1693 0x333652222554443636326544433222653444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1704 : batch 24 1704 0x6262222222222262363262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1728 : batch 8 1728 0x222226444422444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1736 : batch 1 1736 0x2443433355544424653332444635554422532423322242253 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1737 : batch 23 1737 0x44444433333333333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1760 : batch 4 1760 0x2624442632624444442232624444433633 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1764 : batch 4 1764 0x55255555363222363 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1768 : batch 17 1768 0x222222466222332332262223232262223 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1785 : batch 15 1785 0x22522522222236336336344426236322244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1800 : batch 6 1800 0x33223333566546626562622226654 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1806 : batch 18 1806 0x636265222222555 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1824 : batch 8 1824 0x44634354444422254444454522254444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1832 : batch 21 1832 0x255435222524236222334256553342222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1853 : batch 3 1853 0x0 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1856 : batch 1 1856 0x423522232644653552242342644442324443343644 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1857 : batch 15 1857 0x442244445445442225442222333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1872 : batch 20 1872 0x22444444334443244643244643544262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1892 : batch 6 1892 0x555442466242426222246545455444545 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1898 : batch 22 1898 0x43433333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1920 : batch 1 1920 0x33233225562422222622642425353432445255323555534636626226255433422365553535525346332226642262254333346456222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1921 : batch 15 1921 0x22444463444422442245335255322253 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1936 : batch 1 1936 0x2252654646325522655654645232323544446256242222343444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1937 : batch 31 1937 0x44444444442444444463332222225626 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1968 : batch 20 1968 0x22255565222222263363222362 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t1988 : batch 28 1988 0x5244546455444544224222262262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2016 : batch 1 2016 0x4225555654422445465563534225466445652224445453262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2017 : batch 33 2017 0x4422444444442223622234344552255 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2050 : batch 62 2050 0x444442442244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2112 : batch 68 2112 0x222262262222622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2180 : batch 28 2180 0x3535535222262333262222222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2208 : batch 48 2208 0x44454245444224545444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2256 : batch 48 2256 0x44444444422262662626 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2304 : batch 1 2304 0x2246222464554642222642222226244445444144541414111552525722225217121111111722252525636636666227747747772226222732232362220222222222022222222222211321322212222222222014171117744774477733333335331331133133331333333553044406166361166666644774774777732222222222222113213222222222222201417111774474477722220636636366602225011115444444454454505455555555555111557222272672211111117111127266633636744744444222222535921139159991595595553539920441111111441114444335855535992113915999159559553539920444889903363311111113111113333377374999425535921139159991595191553559204919199119919199945553599211391599915951915355920449889070227227760111151111555555555555506644 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2305 : batch 26 2305 0x4462444442262444226654444643636344 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2331 : batch 19 2331 0x2224442262652223332652533363344362 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2350 : batch 22 2350 0x56464422464664332326222222222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2372 : batch 12 2372 0x333322222556654362645656564464622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2384 : batch 16 2384 0x22234342224624444363 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2400 : batch 8 2400 0x44664426262333633444634436344 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2408 : batch 32 2408 0x3632222222323363333332 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2440 : batch 24 2440 0x2242244565464226542222236333333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2464 : batch 12 2464 0x333222336333262646444333444423444334 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2476 : batch 13 2476 0x346634222246624333262332343444224 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2489 : batch 23 2489 0x56533623362336255244322444436434333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2512 : batch 16 2512 0x62224422242363244444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2528 : batch 8 2528 0x362236422233633444423344444224444433 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2536 : batch 24 2536 0x326366225622244642444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2560 : batch 8 2560 0x4624642222222653262333443222222322222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2568 : batch 15 2568 0x22222226244642233336344643333322222222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2583 : batch 17 2583 0x33444224444424444446266666622363322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2600 : batch 24 2600 0x4444442444444444442233 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2624 : batch 1 2624 0x22233334442222223623642433334444643633336233364332222226436333362 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2625 : batch 9 2625 0x652222334222646332263222233334224422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2634 : batch 22 2634 0x24554332224434344444433444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2656 : batch 24 2656 0x666422333224426363223343446222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2680 : batch 10 2680 0x4346346243463346222242226226222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2690 : batch 6 2690 0x363626264222222666366632262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2696 : batch 7 2696 0x4444446644442244433333322444444444444422444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2703 : batch 25 2703 0x22422646222262222226244444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2728 : batch 30 2728 0x3333224444443333422234344 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2758 : batch 19 2758 0x4444446444446444444442444444444263622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2777 : batch 39 2777 0x4444444444222223333222433222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2816 : batch 38 2816 0x222434634346334364364565 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2854 : batch 58 2854 0x666626262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2912 : batch 32 2912 0x46422226433363332332 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2944 : batch 41 2944 0x662266363465363222333222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t2985 : batch 28 2985 0x464462262646634664663663 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3013 : batch 50 3013 0x2624434354332432222363 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3063 : batch 18 3063 0x4455222255254542426223346222422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3081 : batch 23 3081 0x542634252255 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3104 : batch 1 3104 0x22642324653222444454441444541414111552525722252521712111111172252525634436666422774774777722262223732232362220222222220222222232222211321322122222222220151711177477447773333333353313311331333133333355304540644634116666644774774777773222222232222221132132222222222220151711177474477722220644634366602223011115444444522225022225222522252221337222323237222111111711123234634444474454454552222229565921139159915955955565399250454111111411144453358559565992113915991595595565399220444589930444444414444314444443444344999952955359211391599159519155355925049491991191919995595535992113915991595191535592204495893044022323333302211511222252225522252044 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3105 : batch 31 3105 0x444644622322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3136 : batch 8 3136 0x2656325643422326225665 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3144 : batch 24 3144 0x442233326626544633424222224244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3168 : batch 31 3168 0x33352222234552622444354444335 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3199 : batch 13 3199 0x4354343222322442256432454523364 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3212 : batch 24 3212 0x335332452222644433223532444422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3236 : batch 28 3236 0x2222223234423342544455 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3264 : batch 8 3264 0x6346344332225226242433362336664325636 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3272 : batch 24 3272 0x55544445444462252444256 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3296 : batch 16 3296 0x5644224222422226662434256264 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3312 : batch 16 3312 0x34422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3328 : batch 1 3328 0x2436444225562244434444141114141114111144444444033333333331333131113444444444441414141114111424444444424011333333333333304 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3329 : batch 20 3329 0x254335322454343423344343322532444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3349 : batch 43 3349 0x55566522626222542444626 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3392 : batch 18 3392 0x54225443333322522624322224422322336 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3410 : batch 23 3410 0x4455445444444224442522266455422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3433 : batch 25 3433 0x6352225624425553326326554454 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3458 : batch 15 3458 0x4444433342355362242454222265322623252 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3473 : batch 25 3473 0x6256422232333323322666223 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3498 : batch 30 3498 0x255236623222244555522233 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3528 : batch 23 3528 0x332552652246444442464564444426 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3551 : batch 25 3551 0x44432365652222433266224233324 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3576 : batch 65 3576 0x45224424255352 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3641 : batch 57 3641 0x25223355553322623 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3698 : batch 54 3698 0x6222523222452342 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3752 : batch 64 3752 0x22334225242222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3816 : batch 32 3816 0x55224443434355444445555436 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3848 : batch 24 3848 0x234224422334262334266226662 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3872 : batch 39 3872 0x66666665333666222362362666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3911 : batch 32 3911 0x2432664443245552223643524643 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3943 : batch 25 3943 0x5522555244444446664564446 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t3968 : batch 32 3968 0x253545442442244554242663662 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4000 : batch 23 4000 0x4442244223333226446554444655242 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4023 : batch 17 4023 0x555555225633644633644656336 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4040 : batch 28 4040 0x666654654462462255445252222522 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4068 : batch 32 4068 0x2523354554334325522326266225 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4100 : batch 24 4100 0x626644666222222222444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4124 : batch 20 4124 0x2224432244442222266226444444442244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4144 : batch 16 4144 0x64222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4160 : batch 4 4160 0x62224652322622465634326422265232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4164 : batch 17 4164 0x2444354242444224243324433433442334 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4181 : batch 19 4181 0x22662232536226622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4200 : batch 26 4200 0x442444436344622222225224464442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4226 : batch 30 4226 0x2244525342666225222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4256 : batch 34 4256 0x22224455225622264644464443 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4290 : batch 38 4290 0x4555644442643233 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4328 : batch 34 4328 0x445453322243566334224446445 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4362 : batch 60 4362 0x34342243444232444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4422 : batch 74 4422 0x626642224 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4496 : batch 56 4496 0x444464444422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4552 : batch 28 4552 0x522264225422225555523545552 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4580 : batch 28 4580 0x333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4608 : batch 1 4608 0x4634653246555525555526222252151121122522226222522335302445452335555464444444141141111744444444744444440333353353331331533333555546444444447444444117444444474444747772777703333333533337366670 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4609 : batch 31 4609 0x2555556554443562256226333323 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4640 : batch 12 4640 0x45555226422235522566555435365454355 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4652 : batch 35 4652 0x33232324242664326226622525 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4687 : batch 25 4687 0x25653445552452455544 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4712 : batch 24 4712 0x63352542244222545222225 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4736 : batch 26 4736 0x42366432222223333332266222263322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4762 : batch 14 4762 0x25456552262222655222253542433 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4776 : batch 24 4776 0x2646524545244442244442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4800 : batch 12 4800 0x424364322632654422653222544463364252 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4812 : batch 28 4812 0x4444454444226455222346666262 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4840 : batch 24 4840 0x6466 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4864 : batch 8 4864 0x24554224622522222222222111211122522222222206 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4872 : batch 44 4872 0x6662555455444222223232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4916 : batch 20 4916 0x64243234463342633254545463632 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4936 : batch 24 4936 0x422544525555552255655 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4960 : batch 31 4960 0x444566565622626222466322246622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t4991 : batch 9 4991 0x444333336245524223624552443333346644 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5000 : batch 24 5000 0x355553533355665256222525622322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5024 : batch 32 5024 0x2263324453224446244642544 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5056 : batch 12 5056 0x43454322452555545234423322633222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5068 : batch 28 5068 0x33222255555535444424664 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5096 : batch 56 5096 0x666666626543525 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5152 : batch 70 5152 0x2235555555356 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5222 : batch 38 5222 0x63542453335225332253333322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5260 : batch 58 5260 0x5545554222233322253 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5318 : batch 58 5318 0x25544 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5376 : batch 18 5376 0x6224444444444444424222222366336666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5394 : batch 46 5394 0x4244444444666262322244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5440 : batch 39 5440 0x2226442422226622632224443244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5479 : batch 29 5479 0x2262225256663623622433322433 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5508 : batch 22 5508 0x22433222464242443332233326266264 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5530 : batch 45 5530 0x44232233236666233434433 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5575 : batch 26 5575 0x4466446422233423323342222554 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5601 : batch 36 5601 0x42244224243342233334342443 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5637 : batch 39 5637 0x344422634233322422452626223 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5676 : batch 52 5676 0x2624446222323444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5728 : batch 32 5728 0x266322664424464664444422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5760 : batch 12 5760 0x56263242266442226622222622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5772 : batch 44 5772 0x62644244333334442222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5816 : batch 24 5816 0x552522522556565633634 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5840 : batch 26 5840 0x4252332363252233223433333422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5866 : batch 41 5866 0x4622642622556466466666663 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5907 : batch 49 5907 0x333223224322442222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t5956 : batch 71 5956 0x22244263266 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6027 : batch 74 6027 0x444433223226 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6101 : batch 59 6101 0x2326344432223 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6160 : batch 48 6160 0x25564325422225262453 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6208 : batch 1 6208 0x2334224435322555555555551555111186222222222111111111111122222222222015551555555555550 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6209 : batch 39 6209 0x2332435266524444243244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6248 : batch 35 6248 0x44442224435422454642522524 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6283 : batch 52 6283 0x224425244323523443445 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6335 : batch 43 6335 0x223326454446224224225245 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6378 : batch 54 6378 0x5555332624444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6432 : batch 32 6432 0x325444444244422223423423 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6464 : batch 26 6464 0x222252423526644254236626662245 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6490 : batch 35 6490 0x26445536264332223356324422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6525 : batch 19 6525 0x646456462424526233422622222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6544 : batch 35 6544 0x4342642623332643563443232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6579 : batch 21 6579 0x42422532233234234456242 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6600 : batch 43 6600 0x325424434354464454544634 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6643 : batch 79 6643 0x66222522 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6722 : batch 81 6722 0x22545252 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6803 : batch 87 6803 0x433354 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6890 : batch 40 6890 0x26564236623333325462662 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6930 : batch 38 6930 0x4343454552343522424624224 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t6968 : batch 56 6968 0x555544444444424464 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7024 : batch 32 7024 0x242446555242422522442442352 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7056 : batch 35 7056 0x3552535542542424242554445252 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7091 : batch 73 7091 0x333442444642 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7164 : batch 23 7164 0x52245426452242224222622544244424 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7187 : batch 36 7187 0x53443434232464533234334333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7223 : batch 42 7223 0x434343555464424455442444524 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7265 : batch 39 7265 0x34242643454654644445445445 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7304 : batch 32 7304 0x2262225225532325465544654 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7336 : batch 40 7336 0x3232334443325522664323423 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7376 : batch 55 7376 0x6233222545443444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7431 : batch 69 7431 0x4443333644222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7500 : batch 56 7500 0x4244444245452332655 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7556 : batch 66 7556 0x242422344333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7622 : batch 66 7622 0x662342554254 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7688 : batch 43 7688 0x2552444424656652233232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7731 : batch 53 7731 0x2342662322225455654 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7784 : batch 64 7784 0x4342224444244525 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7848 : batch 40 7848 0x66625252454554554322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7888 : batch 32 7888 0x2263665536366355555354354 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7920 : batch 24 7920 0x562533322224223532444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7944 : batch 32 7944 0x44262445426543342434434232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t7976 : batch 56 7976 0x25444442344444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8032 : batch 43 8032 0x5364424444626225325325 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8075 : batch 38 8075 0x52555222422432552442422446 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8113 : batch 36 8113 0x466354422444243242462424534 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8149 : batch 56 8149 0x35525556666636264442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8205 : batch 93 8205 0x662 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8298 : batch 82 8298 0x26226232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8380 : batch 51 8380 0x33343333662644244644 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8431 : batch 17 8431 0x0 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8448 : batch 1 8448 0x446446444223333333331311111113111133333333333330 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8449 : batch 71 8449 0x4425244422433 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8520 : batch 51 8520 0x223444422234632323433 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8571 : batch 37 8571 0x233464462336233444444444442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8608 : batch 47 8608 0x23434634245555632362 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8655 : batch 49 8655 0x364442334225533332 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8704 : batch 32 8704 0x222224442264265222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8736 : batch 36 8736 0x223442424222233522364264 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8772 : batch 60 8772 0x6323625524342222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8832 : batch 57 8832 0x4424224445222443424 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8889 : batch 50 8889 0x24424426266644444562626 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t8939 : batch 79 8939 0x24222444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9018 : batch 77 9018 0x44442464646 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9095 : batch 82 9095 0x44423266 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9177 : batch 47 9177 0x43462445224644464646 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9224 : batch 32 9224 0x4422653352252552643222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9256 : batch 24 9256 0x5333322233533 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9280 : batch 1 9280 0x2624655555551111111151131111115553555044444441111111141141111114444444043555555551111111511311111155535550444444441111111411411111144444440 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9281 : batch 39 9281 0x56533343524546622425444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9320 : batch 56 9320 0x266222454332222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9376 : batch 40 9376 0x42665264462444442223522 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9416 : batch 40 9416 0x625355632265454254445424 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9456 : batch 48 9456 0x22222233322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9504 : batch 44 9504 0x664246622442522422253 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9548 : batch 52 9548 0x23624322324532625 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9600 : batch 40 9600 0x352545432662632342433244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9640 : batch 32 9640 0x22352445524322262242 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9672 : batch 36 9672 0x6255332222245426634545432 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9708 : batch 76 9708 0x2242253362 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9784 : batch 74 9784 0x23352255322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9858 : batch 76 9858 0x2266433643 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t9934 : batch 70 9934 0x42442366363 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10004 : batch 49 10004 0x3642222245454222333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10053 : batch 50 10053 0x35555524524266232434 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10103 : batch 28 10103 0x33233543255433446232442422442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10131 : batch 45 10131 0x46254262652656325335525 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10176 : batch 35 10176 0x5555443542456632232622 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10211 : batch 74 10211 0x223444662552 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10285 : batch 39 10285 0x625222444346222422622464 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10324 : batch 44 10324 0x622262436552243 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10368 : batch 34 10368 0x2322223366463322246334 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10402 : batch 30 10402 0x5556464435234335353 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10432 : batch 32 10432 0x4555244423464332443243 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10464 : batch 56 10464 0x2622266344345232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10520 : batch 75 10520 0x44544454524 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10595 : batch 81 10595 0x525544332 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10676 : batch 76 10676 0x233555 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10752 : batch 1 10752 0x22233352522244443444441141111411111114444444475550222511511115111111224444347444411411114111111144444447552022225244540 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10753 : batch 53 10753 0x22342225623525252 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10806 : batch 18 10806 0x5553333343224333244324 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10824 : batch 24 10824 0x244334445322232532443253242 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10848 : batch 36 10848 0x42233422344424224422464 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10884 : batch 38 10884 0x24426322626424424244662 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10922 : batch 57 10922 0x2226625555442224444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t10979 : batch 34 10979 0x333666225352232426242352263 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11013 : batch 49 11013 0x2422222324525244356 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11062 : batch 46 11062 0x526532352446264254 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11108 : batch 28 11108 0x233226566626666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11136 : batch 25 11136 0x5365423525643665423425232323522 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11161 : batch 47 11161 0x2255325225324464 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11208 : batch 32 11208 0x5254552252224446624344344 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11240 : batch 56 11240 0x325442342232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11296 : batch 75 11296 0x5443453446 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11371 : batch 83 11371 0x2442343 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11454 : batch 75 11454 0x252332222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11529 : batch 55 11529 0x222262646424442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11584 : batch 51 11584 0x2446366336344644364364 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11635 : batch 30 11635 0x6646624662425224442224446535 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11665 : batch 71 11665 0x555262332332 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11736 : batch 54 11736 0x42246244263244344342 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11790 : batch 54 11790 0x62332364366362332 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11844 : batch 51 11844 0x244444222444222444222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11895 : batch 31 11895 0x4244434242442642433462433322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11926 : batch 50 11926 0x444444423244443224444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t11976 : batch 45 11976 0x442444344433334334223 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12021 : batch 75 12021 0x4424 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12096 : batch 62 12096 0x4444444446662642 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12158 : batch 76 12158 0x22464662 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12234 : batch 58 12234 0x456442446244333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12292 : batch 56 12292 0x46644252645642522 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12348 : batch 36 12348 0x5662652222236223253426 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12384 : batch 42 12384 0x2245564333343342255654 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12426 : batch 53 12426 0x44456664444254422342 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12479 : batch 55 12479 0x366352522362535656 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12534 : batch 46 12534 0x6466224226442466225252 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12580 : batch 52 12580 0x643424566262654462446 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12632 : batch 40 12632 0x64356525553 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12672 : batch 8 12672 0x46645452542264526263664 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12680 : batch 32 12680 0x323352422353555334425244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12712 : batch 36 12712 0x56465453223532445545542 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12748 : batch 52 12748 0x2365265444236422444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12800 : batch 66 12800 0x46666343435 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12866 : batch 88 12866 0x444666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t12954 : batch 70 12954 0x62636444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13024 : batch 64 13024 0x2646624654 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13088 : batch 32 13088 0x26422542432425656252552555 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13120 : batch 26 13120 0x422433343644246464462644424444422 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13146 : batch 46 13146 0x223253226646436464646 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13192 : batch 32 13192 0x2466466464656566646242664 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13224 : batch 31 13224 0x6363664555626266662462535425 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13255 : batch 32 13255 0x2242632426222664522226452 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13287 : batch 57 13287 0x6666226466443643 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13344 : batch 36 13344 0x32535332354243244222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13380 : batch 57 13380 0x22266666666246462 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13437 : batch 29 13437 0x66443664224664426634426222233 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13466 : batch 52 13466 0x2626666662262365336 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13518 : batch 70 13518 0x66643643426662 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13588 : batch 60 13588 0x25246652622665 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13648 : batch 64 13648 0x66664622666666666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13712 : batch 79 13712 0x362546556 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13791 : batch 53 13791 0x4442444422445552655626 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13844 : batch 52 13844 0x666265324534462444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13896 : batch 56 13896 0x6666662265226226 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t13952 : batch 56 13952 0x4234644645565626 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14008 : batch 52 14008 0x26256452442454643223 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14060 : batch 50 14060 0x2666626662656336526666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14110 : batch 42 14110 0x2262266224666666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14152 : batch 14 14152 0x4443233424224666666222262263663 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14166 : batch 42 14166 0x5665562262262555 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14208 : batch 13 14208 0x2664662666265226442452224523442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14221 : batch 48 14221 0x25666222466662355652256 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14269 : batch 43 14269 0x665524466533555266263666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14312 : batch 75 14312 0x334554454 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14387 : batch 79 14387 0x4444444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14466 : batch 95 14466 0x666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14561 : batch 63 14561 0x434426444464342 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14624 : batch 64 14624 0x66434466662646 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14688 : batch 40 14688 0x66332666666332666324444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14728 : batch 37 14728 0x666666666666666666266626646 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14765 : batch 51 14765 0x66262666226366266263 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14816 : batch 46 14816 0x26636366666222436333666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14862 : batch 63 14862 0x62662662666666666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14925 : batch 59 14925 0x664644443624666266 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t14984 : batch 61 14984 0x666666666642646463 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15045 : batch 58 15045 0x3636226666664442666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15103 : batch 81 15103 0x666666666 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15184 : batch 94 15184 0x366 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15278 : batch 82 15278 0x633 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15360 : batch 38 15360 0x4223553425242244343344224 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15398 : batch 48 15398 0x222253423544322443332452 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15446 : batch 42 15446 0x35524444252 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15488 : batch 32 15488 0x23322444454244244435422445544 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15520 : batch 34 15520 0x4242442242232244535454332 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15554 : batch 32 15554 0x44444232444254244443244542222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15586 : batch 39 15586 0x3424444435545524254423233 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15625 : batch 49 15625 0x33324445553244345234434 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15674 : batch 20 15674 0x25432523244524224322222534445 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15694 : batch 36 15694 0x2242335554223235423332343445 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15730 : batch 46 15730 0x4455222244442242243355 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15776 : batch 32 15776 0x42322252333343324323 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15808 : batch 32 15808 0x24522444533344444325534344322 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15840 : batch 57 15840 0x2455233243444443352 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15897 : batch 76 15897 0x35534443442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t15973 : batch 73 15973 0x4224444244542 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16046 : batch 88 16046 0x225222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16134 : batch 44 16134 0x335544224324325222323 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16178 : batch 46 16178 0x224434344444344444333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16224 : batch 43 16224 0x22224545452555554424443333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16267 : batch 43 16267 0x2554252323444455442232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16310 : batch 18 16310 0x5522335244443524223524525 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16328 : batch 48 16328 0x23442444224422222224 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16376 : batch 40 16376 0x442422425522244444244545444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16416 : batch 38 16416 0x2443334442444223222333242334 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16454 : batch 43 16454 0x35532243343224322255245 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16497 : batch 44 16497 0x4435245442444225334444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16541 : batch 43 16541 0x33235555224342344434323 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16584 : batch 40 16584 0x442422524442444242334232242 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16624 : batch 80 16624 0x34334332 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16704 : batch 65 16704 0x5523333324334334 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16769 : batch 83 16769 0x342344 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16852 : batch 63 16852 0x55552555552442444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16915 : batch 49 16915 0x243424333444422554454424 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t16964 : batch 60 16964 0x4454422425223 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17024 : batch 40 17024 0x43422242454525444425544544 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17064 : batch 40 17064 0x2525525545245553322535 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17104 : batch 52 17104 0x25555244442233344445 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17156 : batch 50 17156 0x5553334222445323252444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17206 : batch 42 17206 0x22333433352552244342222222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17248 : batch 51 17248 0x24442244442554443532355 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17299 : batch 45 17299 0x5554442335444555 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17344 : batch 34 17344 0x23322422255544455355325532 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17378 : batch 76 17378 0x44444324444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17454 : batch 81 17454 0x555444222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17535 : batch 68 17535 0x233332454544545 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17603 : batch 61 17603 0x444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17664 : batch 24 17664 0x2234444444322222233433344433242 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17688 : batch 48 17688 0x2325223222443224422222 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17736 : batch 56 17736 0x323322222332222444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17792 : batch 32 17792 0x2444444424342333343445332252 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17824 : batch 50 17824 0x44243344444435334442 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17874 : batch 50 17874 0x23232324334344444444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17924 : batch 54 17924 0x242323323244444423 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t17978 : batch 37 17978 0x323442244224223254452252232 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t18015 : batch 41 18015 0x435234224243324324244243 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t18056 : batch 38 18056 0x442222444322444422333334444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t18094 : batch 52 18094 0x44444444433333323333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t18146 : batch 34 18146 0x2224242424332333322422333 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t18180 : batch 64 18180 0x45244442444 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t18244 : batch 68 18244 0x5224244 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t18312 : batch 53 18312 0x32434442254222424242 = true := by decide +kernel

set_option maxHeartbeats 0 in
abbrev t18365 : batch 67 18365 0x44233 = true := by decide +kernel

theorem span0 : Covered 0 192 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t0) (Covered.of t1)) (Covered.join (Covered.of t8) (Covered.of t16))) (Covered.join (Covered.join (Covered.of t17) (Covered.of t40)) (Covered.join (Covered.of t67) (Covered.of t84)))) (Covered.join (Covered.join (Covered.join (Covered.of t96) (Covered.of t100)) (Covered.join (Covered.of t116) (Covered.of t128))) (Covered.join (Covered.join (Covered.of t129) (Covered.of t136)) (Covered.join (Covered.of t137) (Covered.of t164)))))

theorem span192 : Covered 192 388 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t192) (Covered.of t194)) (Covered.join (Covered.of t200) (Covered.of t213))) (Covered.join (Covered.join (Covered.of t232) (Covered.of t246)) (Covered.join (Covered.of t260) (Covered.of t276)))) (Covered.join (Covered.join (Covered.join (Covered.of t288) (Covered.of t296)) (Covered.join (Covered.of t320) (Covered.of t324))) (Covered.join (Covered.join (Covered.of t335) (Covered.of t354)) (Covered.join (Covered.of t368) (Covered.of t384)))))

theorem span388 : Covered 388 798 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t388) (Covered.of t396)) (Covered.join (Covered.of t416) (Covered.of t424))) (Covered.join (Covered.join (Covered.of t448) (Covered.of t464)) (Covered.join (Covered.of t480) (Covered.of t488)))) (Covered.join (Covered.join (Covered.join (Covered.of t512) (Covered.of t513)) (Covered.join (Covered.of t569) (Covered.of t610))) (Covered.join (Covered.join (Covered.of t672) (Covered.of t712)) (Covered.join (Covered.of t742) (Covered.of t776)))))

theorem span798 : Covered 798 1010 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t798) (Covered.of t804)) (Covered.join (Covered.of t835) (Covered.of t864))) (Covered.join (Covered.join (Covered.of t872) (Covered.of t896)) (Covered.join (Covered.of t904) (Covered.of t912)))) (Covered.join (Covered.join (Covered.join (Covered.of t932) (Covered.of t954)) (Covered.join (Covered.of t960) (Covered.of t961))) (Covered.join (Covered.join (Covered.of t968) (Covered.of t970)) (Covered.join (Covered.of t992) (Covered.of t1000)))))

theorem span1010 : Covered 1010 1184 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t1010) (Covered.of t1024)) (Covered.join (Covered.of t1025) (Covered.of t1032))) (Covered.join (Covered.join (Covered.of t1033) (Covered.of t1056)) (Covered.join (Covered.of t1064) (Covered.of t1078)))) (Covered.join (Covered.join (Covered.join (Covered.of t1088) (Covered.of t1089)) (Covered.join (Covered.of t1096) (Covered.of t1097))) (Covered.join (Covered.join (Covered.of t1120) (Covered.of t1126)) (Covered.join (Covered.of t1138) (Covered.of t1154)))))

theorem span1184 : Covered 1184 1523 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t1184) (Covered.of t1196)) (Covered.join (Covered.of t1216) (Covered.of t1226))) (Covered.join (Covered.join (Covered.of t1248) (Covered.of t1249)) (Covered.join (Covered.of t1256) (Covered.of t1278)))) (Covered.join (Covered.join (Covered.join (Covered.of t1312) (Covered.of t1345)) (Covered.join (Covered.of t1376) (Covered.of t1380))) (Covered.join (Covered.join (Covered.of t1408) (Covered.of t1445)) (Covered.join (Covered.of t1470) (Covered.of t1476)))))

theorem span1523 : Covered 1523 1728 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t1523) (Covered.of t1536)) (Covered.join (Covered.of t1537) (Covered.of t1572))) (Covered.join (Covered.join (Covered.of t1584) (Covered.of t1600)) (Covered.join (Covered.of t1601) (Covered.of t1608)))) (Covered.join (Covered.join (Covered.join (Covered.of t1609) (Covered.of t1624)) (Covered.join (Covered.of t1632) (Covered.of t1664))) (Covered.join (Covered.join (Covered.of t1665) (Covered.of t1672)) (Covered.join (Covered.of t1693) (Covered.of t1704)))))

theorem span1728 : Covered 1728 1898 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t1728) (Covered.of t1736)) (Covered.join (Covered.of t1737) (Covered.of t1760))) (Covered.join (Covered.join (Covered.of t1764) (Covered.of t1768)) (Covered.join (Covered.of t1785) (Covered.of t1800)))) (Covered.join (Covered.join (Covered.join (Covered.of t1806) (Covered.of t1824)) (Covered.join (Covered.of t1832) (Covered.of t1853))) (Covered.join (Covered.join (Covered.of t1856) (Covered.of t1857)) (Covered.join (Covered.of t1872) (Covered.of t1892)))))

theorem span1898 : Covered 1898 2331 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t1898) (Covered.of t1920)) (Covered.join (Covered.of t1921) (Covered.of t1936))) (Covered.join (Covered.join (Covered.of t1937) (Covered.of t1968)) (Covered.join (Covered.of t1988) (Covered.of t2016)))) (Covered.join (Covered.join (Covered.join (Covered.of t2017) (Covered.of t2050)) (Covered.join (Covered.of t2112) (Covered.of t2180))) (Covered.join (Covered.join (Covered.of t2208) (Covered.of t2256)) (Covered.join (Covered.of t2304) (Covered.of t2305)))))

theorem span2331 : Covered 2331 2600 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t2331) (Covered.of t2350)) (Covered.join (Covered.of t2372) (Covered.of t2384))) (Covered.join (Covered.join (Covered.of t2400) (Covered.of t2408)) (Covered.join (Covered.of t2440) (Covered.of t2464)))) (Covered.join (Covered.join (Covered.join (Covered.of t2476) (Covered.of t2489)) (Covered.join (Covered.of t2512) (Covered.of t2528))) (Covered.join (Covered.join (Covered.of t2536) (Covered.of t2560)) (Covered.join (Covered.of t2568) (Covered.of t2583)))))

theorem span2600 : Covered 2600 2985 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t2600) (Covered.of t2624)) (Covered.join (Covered.of t2625) (Covered.of t2634))) (Covered.join (Covered.join (Covered.of t2656) (Covered.of t2680)) (Covered.join (Covered.of t2690) (Covered.of t2696)))) (Covered.join (Covered.join (Covered.join (Covered.of t2703) (Covered.of t2728)) (Covered.join (Covered.of t2758) (Covered.of t2777))) (Covered.join (Covered.join (Covered.of t2816) (Covered.of t2854)) (Covered.join (Covered.of t2912) (Covered.of t2944)))))

theorem span2985 : Covered 2985 3328 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t2985) (Covered.of t3013)) (Covered.join (Covered.of t3063) (Covered.of t3081))) (Covered.join (Covered.join (Covered.of t3104) (Covered.of t3105)) (Covered.join (Covered.of t3136) (Covered.of t3144)))) (Covered.join (Covered.join (Covered.join (Covered.of t3168) (Covered.of t3199)) (Covered.join (Covered.of t3212) (Covered.of t3236))) (Covered.join (Covered.join (Covered.of t3264) (Covered.of t3272)) (Covered.join (Covered.of t3296) (Covered.of t3312)))))

theorem span3328 : Covered 3328 3848 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t3328) (Covered.of t3329)) (Covered.join (Covered.of t3349) (Covered.of t3392))) (Covered.join (Covered.join (Covered.of t3410) (Covered.of t3433)) (Covered.join (Covered.of t3458) (Covered.of t3473)))) (Covered.join (Covered.join (Covered.join (Covered.of t3498) (Covered.of t3528)) (Covered.join (Covered.of t3551) (Covered.of t3576))) (Covered.join (Covered.join (Covered.of t3641) (Covered.of t3698)) (Covered.join (Covered.of t3752) (Covered.of t3816)))))

theorem span3848 : Covered 3848 4226 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t3848) (Covered.of t3872)) (Covered.join (Covered.of t3911) (Covered.of t3943))) (Covered.join (Covered.join (Covered.of t3968) (Covered.of t4000)) (Covered.join (Covered.of t4023) (Covered.of t4040)))) (Covered.join (Covered.join (Covered.join (Covered.of t4068) (Covered.of t4100)) (Covered.join (Covered.of t4124) (Covered.of t4144))) (Covered.join (Covered.join (Covered.of t4160) (Covered.of t4164)) (Covered.join (Covered.of t4181) (Covered.of t4200)))))

theorem span4226 : Covered 4226 4762 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t4226) (Covered.of t4256)) (Covered.join (Covered.of t4290) (Covered.of t4328))) (Covered.join (Covered.join (Covered.of t4362) (Covered.of t4422)) (Covered.join (Covered.of t4496) (Covered.of t4552)))) (Covered.join (Covered.join (Covered.join (Covered.of t4580) (Covered.of t4608)) (Covered.join (Covered.of t4609) (Covered.of t4640))) (Covered.join (Covered.join (Covered.of t4652) (Covered.of t4687)) (Covered.join (Covered.of t4712) (Covered.of t4736)))))

theorem span4762 : Covered 4762 5152 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t4762) (Covered.of t4776)) (Covered.join (Covered.of t4800) (Covered.of t4812))) (Covered.join (Covered.join (Covered.of t4840) (Covered.of t4864)) (Covered.join (Covered.of t4872) (Covered.of t4916)))) (Covered.join (Covered.join (Covered.join (Covered.of t4936) (Covered.of t4960)) (Covered.join (Covered.of t4991) (Covered.of t5000))) (Covered.join (Covered.join (Covered.of t5024) (Covered.of t5056)) (Covered.join (Covered.of t5068) (Covered.of t5096)))))

theorem span5152 : Covered 5152 5772 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t5152) (Covered.of t5222)) (Covered.join (Covered.of t5260) (Covered.of t5318))) (Covered.join (Covered.join (Covered.of t5376) (Covered.of t5394)) (Covered.join (Covered.of t5440) (Covered.of t5479)))) (Covered.join (Covered.join (Covered.join (Covered.of t5508) (Covered.of t5530)) (Covered.join (Covered.of t5575) (Covered.of t5601))) (Covered.join (Covered.join (Covered.of t5637) (Covered.of t5676)) (Covered.join (Covered.of t5728) (Covered.of t5760)))))

theorem span5772 : Covered 5772 6464 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t5772) (Covered.of t5816)) (Covered.join (Covered.of t5840) (Covered.of t5866))) (Covered.join (Covered.join (Covered.of t5907) (Covered.of t5956)) (Covered.join (Covered.of t6027) (Covered.of t6101)))) (Covered.join (Covered.join (Covered.join (Covered.of t6160) (Covered.of t6208)) (Covered.join (Covered.of t6209) (Covered.of t6248))) (Covered.join (Covered.join (Covered.of t6283) (Covered.of t6335)) (Covered.join (Covered.of t6378) (Covered.of t6432)))))

theorem span6464 : Covered 6464 7187 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t6464) (Covered.of t6490)) (Covered.join (Covered.of t6525) (Covered.of t6544))) (Covered.join (Covered.join (Covered.of t6579) (Covered.of t6600)) (Covered.join (Covered.of t6643) (Covered.of t6722)))) (Covered.join (Covered.join (Covered.join (Covered.of t6803) (Covered.of t6890)) (Covered.join (Covered.of t6930) (Covered.of t6968))) (Covered.join (Covered.join (Covered.of t7024) (Covered.of t7056)) (Covered.join (Covered.of t7091) (Covered.of t7164)))))

theorem span7187 : Covered 7187 7944 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t7187) (Covered.of t7223)) (Covered.join (Covered.of t7265) (Covered.of t7304))) (Covered.join (Covered.join (Covered.of t7336) (Covered.of t7376)) (Covered.join (Covered.of t7431) (Covered.of t7500)))) (Covered.join (Covered.join (Covered.join (Covered.of t7556) (Covered.of t7622)) (Covered.join (Covered.of t7688) (Covered.of t7731))) (Covered.join (Covered.join (Covered.of t7784) (Covered.of t7848)) (Covered.join (Covered.of t7888) (Covered.of t7920)))))

theorem span7944 : Covered 7944 8704 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t7944) (Covered.of t7976)) (Covered.join (Covered.of t8032) (Covered.of t8075))) (Covered.join (Covered.join (Covered.of t8113) (Covered.of t8149)) (Covered.join (Covered.of t8205) (Covered.of t8298)))) (Covered.join (Covered.join (Covered.join (Covered.of t8380) (Covered.of t8431)) (Covered.join (Covered.of t8448) (Covered.of t8449))) (Covered.join (Covered.join (Covered.of t8520) (Covered.of t8571)) (Covered.join (Covered.of t8608) (Covered.of t8655)))))

theorem span8704 : Covered 8704 9456 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t8704) (Covered.of t8736)) (Covered.join (Covered.of t8772) (Covered.of t8832))) (Covered.join (Covered.join (Covered.of t8889) (Covered.of t8939)) (Covered.join (Covered.of t9018) (Covered.of t9095)))) (Covered.join (Covered.join (Covered.join (Covered.of t9177) (Covered.of t9224)) (Covered.join (Covered.of t9256) (Covered.of t9280))) (Covered.join (Covered.join (Covered.of t9281) (Covered.of t9320)) (Covered.join (Covered.of t9376) (Covered.of t9416)))))

theorem span9456 : Covered 9456 10285 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t9456) (Covered.of t9504)) (Covered.join (Covered.of t9548) (Covered.of t9600))) (Covered.join (Covered.join (Covered.of t9640) (Covered.of t9672)) (Covered.join (Covered.of t9708) (Covered.of t9784)))) (Covered.join (Covered.join (Covered.join (Covered.of t9858) (Covered.of t9934)) (Covered.join (Covered.of t10004) (Covered.of t10053))) (Covered.join (Covered.join (Covered.of t10103) (Covered.of t10131)) (Covered.join (Covered.of t10176) (Covered.of t10211)))))

theorem span10285 : Covered 10285 10979 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t10285) (Covered.of t10324)) (Covered.join (Covered.of t10368) (Covered.of t10402))) (Covered.join (Covered.join (Covered.of t10432) (Covered.of t10464)) (Covered.join (Covered.of t10520) (Covered.of t10595)))) (Covered.join (Covered.join (Covered.join (Covered.of t10676) (Covered.of t10752)) (Covered.join (Covered.of t10753) (Covered.of t10806))) (Covered.join (Covered.join (Covered.of t10824) (Covered.of t10848)) (Covered.join (Covered.of t10884) (Covered.of t10922)))))

theorem span10979 : Covered 10979 11790 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t10979) (Covered.of t11013)) (Covered.join (Covered.of t11062) (Covered.of t11108))) (Covered.join (Covered.join (Covered.of t11136) (Covered.of t11161)) (Covered.join (Covered.of t11208) (Covered.of t11240)))) (Covered.join (Covered.join (Covered.join (Covered.of t11296) (Covered.of t11371)) (Covered.join (Covered.of t11454) (Covered.of t11529))) (Covered.join (Covered.join (Covered.of t11584) (Covered.of t11635)) (Covered.join (Covered.of t11665) (Covered.of t11736)))))

theorem span11790 : Covered 11790 12632 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t11790) (Covered.of t11844)) (Covered.join (Covered.of t11895) (Covered.of t11926))) (Covered.join (Covered.join (Covered.of t11976) (Covered.of t12021)) (Covered.join (Covered.of t12096) (Covered.of t12158)))) (Covered.join (Covered.join (Covered.join (Covered.of t12234) (Covered.of t12292)) (Covered.join (Covered.of t12348) (Covered.of t12384))) (Covered.join (Covered.join (Covered.of t12426) (Covered.of t12479)) (Covered.join (Covered.of t12534) (Covered.of t12580)))))

theorem span12632 : Covered 12632 13344 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t12632) (Covered.of t12672)) (Covered.join (Covered.of t12680) (Covered.of t12712))) (Covered.join (Covered.join (Covered.of t12748) (Covered.of t12800)) (Covered.join (Covered.of t12866) (Covered.of t12954)))) (Covered.join (Covered.join (Covered.join (Covered.of t13024) (Covered.of t13088)) (Covered.join (Covered.of t13120) (Covered.of t13146))) (Covered.join (Covered.join (Covered.of t13192) (Covered.of t13224)) (Covered.join (Covered.of t13255) (Covered.of t13287)))))

theorem span13344 : Covered 13344 14166 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t13344) (Covered.of t13380)) (Covered.join (Covered.of t13437) (Covered.of t13466))) (Covered.join (Covered.join (Covered.of t13518) (Covered.of t13588)) (Covered.join (Covered.of t13648) (Covered.of t13712)))) (Covered.join (Covered.join (Covered.join (Covered.of t13791) (Covered.of t13844)) (Covered.join (Covered.of t13896) (Covered.of t13952))) (Covered.join (Covered.join (Covered.of t14008) (Covered.of t14060)) (Covered.join (Covered.of t14110) (Covered.of t14152)))))

theorem span14166 : Covered 14166 15045 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t14166) (Covered.of t14208)) (Covered.join (Covered.of t14221) (Covered.of t14269))) (Covered.join (Covered.join (Covered.of t14312) (Covered.of t14387)) (Covered.join (Covered.of t14466) (Covered.of t14561)))) (Covered.join (Covered.join (Covered.join (Covered.of t14624) (Covered.of t14688)) (Covered.join (Covered.of t14728) (Covered.of t14765))) (Covered.join (Covered.join (Covered.of t14816) (Covered.of t14862)) (Covered.join (Covered.of t14925) (Covered.of t14984)))))

theorem span15045 : Covered 15045 15808 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t15045) (Covered.of t15103)) (Covered.join (Covered.of t15184) (Covered.of t15278))) (Covered.join (Covered.join (Covered.of t15360) (Covered.of t15398)) (Covered.join (Covered.of t15446) (Covered.of t15488)))) (Covered.join (Covered.join (Covered.join (Covered.of t15520) (Covered.of t15554)) (Covered.join (Covered.of t15586) (Covered.of t15625))) (Covered.join (Covered.join (Covered.of t15674) (Covered.of t15694)) (Covered.join (Covered.of t15730) (Covered.of t15776)))))

theorem span15808 : Covered 15808 16584 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t15808) (Covered.of t15840)) (Covered.join (Covered.of t15897) (Covered.of t15973))) (Covered.join (Covered.join (Covered.of t16046) (Covered.of t16134)) (Covered.join (Covered.of t16178) (Covered.of t16224)))) (Covered.join (Covered.join (Covered.join (Covered.of t16267) (Covered.of t16310)) (Covered.join (Covered.of t16328) (Covered.of t16376))) (Covered.join (Covered.join (Covered.of t16416) (Covered.of t16454)) (Covered.join (Covered.of t16497) (Covered.of t16541)))))

theorem span16584 : Covered 16584 17454 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t16584) (Covered.of t16624)) (Covered.join (Covered.of t16704) (Covered.of t16769))) (Covered.join (Covered.join (Covered.of t16852) (Covered.of t16915)) (Covered.join (Covered.of t16964) (Covered.of t17024)))) (Covered.join (Covered.join (Covered.join (Covered.of t17064) (Covered.of t17104)) (Covered.join (Covered.of t17156) (Covered.of t17206))) (Covered.join (Covered.join (Covered.of t17248) (Covered.of t17299)) (Covered.join (Covered.of t17344) (Covered.of t17378)))))

theorem span17454 : Covered 17454 18244 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.of t17454) (Covered.of t17535)) (Covered.join (Covered.of t17603) (Covered.of t17664))) (Covered.join (Covered.join (Covered.of t17688) (Covered.of t17736)) (Covered.join (Covered.of t17792) (Covered.of t17824)))) (Covered.join (Covered.join (Covered.join (Covered.of t17874) (Covered.of t17924)) (Covered.join (Covered.of t17978) (Covered.of t18015))) (Covered.join (Covered.join (Covered.of t18056) (Covered.of t18094)) (Covered.join (Covered.of t18146) (Covered.of t18180)))))

theorem span18244 : Covered 18244 18432 :=
  (Covered.join (Covered.of t18244) (Covered.join (Covered.of t18312) (Covered.of t18365)))

theorem exhaust : Covered 0 18432 :=
  (Covered.join (Covered.join (Covered.join (Covered.join (Covered.join span0 span192) (Covered.join span388 span798)) (Covered.join (Covered.join span1010 span1184) (Covered.join span1523 span1728))) (Covered.join (Covered.join (Covered.join span1898 span2331) (Covered.join span2600 span2985)) (Covered.join (Covered.join span3328 span3848) (Covered.join span4226 (Covered.join span4762 span5152))))) (Covered.join (Covered.join (Covered.join (Covered.join span5772 span6464) (Covered.join span7187 span7944)) (Covered.join (Covered.join span8704 span9456) (Covered.join span10285 span10979))) (Covered.join (Covered.join (Covered.join span11790 span12632) (Covered.join span13344 span14166)) (Covered.join (Covered.join span15045 span15808) (Covered.join span16584 (Covered.join span17454 span18244))))))

open OMA.S_oeis_a325480 SunitWindows
open private primeCap exclude_certified_layout certified_divisor_scan
  SunitWindows.cap_eq_lcm SunitWindows.layout_of_no_divisor SunitWindows.countExceptions_invalid
  from OMAReductions.R_oeis_a325480_R1_H3_R2

/-! ### Consequence for the three largest lengths in the statement

Specialize the window argument of @parton69 to the largest prime support.
This gives the actual OEIS values independently of the other widths.
-/

theorem largest_bound {i m : ℕ} (hi : 34 ≤ i) (hi' : i ≤ 36) (hm : m ∈ S (i+3)) :
    m ≤ terms.getD i 0 := by
  let n := i+3
  have hn : 21 ≤ n ∧ n ≤ 39 := by unfold n; omega
  have hc : primeCap n = 39 := by
    have hu : 37 ≤ n := by unfold n; omega
    unfold primeCap
    split_ifs <;> omega
  let D := if n ≤ 22 then 232792560 else if n ≤ 28 then 80313433200 else
    if n ≤ 30 then 2329089562800 else if n ≤ 36 then 144403552893600 else 5342931457063200
  have hp : 0 < D := by unfold D; split_ifs <;> decide
  have hcap : D = (Finset.Ico 1 (primeCap n)).lcm id := SunitWindows.cap_eq_lcm hn
  by_contra! hmt
  obtain ⟨j,hj,hdiv⟩ : ∃ j < n, (m+j) ∣ D := by
    by_contra! h
    obtain ⟨owner,exp,cof,base,hinj,hdata,hpair⟩ := SunitWindows.layout_of_no_divisor hm.1
      (show n ≤ primeCap n by omega) hp hcap hm.2 h
    apply exclude_certified_layout hn.1 hn.2 _ owner exp cof base hinj hdata hpair
    intro k hk
    rw [hc] at hk ⊢
    exact all_seeds exhaust k hk
  have hlen : terms.length = 37 := by decide
  have hexc := certified_divisor_scan i (by omega) (by omega) (m+j) j hdiv hj
    (by simpa) (by simpa using many hm.1 hm.2)
  rw [Nat.add_sub_cancel] at hexc
  exact SunitWindows.countExceptions_invalid hexc hm

def support37 : Finset ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,43,47,59,61,67,71,73,109,137,157,199,311,313,
   367,439,547,727,733,1091,1093,1097,1103,2179,2203,2207].toFinset

lemma support_primes : ∀ q ∈ insert 2213 (insert 79 support37), q.Prime := by
  intro q hq
  simp only [Finset.mem_insert, support37, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 4096 in
theorem attained (n : ℕ) (hl : 37 ≤ n) (hu : n ≤ 39) : 2175 ∈ S n := by
  interval_cases n
  · exact OMA.R_oeis_a325480_R1.mem_S_of_dvd_prod (by decide) support37
      (by decide +kernel) (fun q hq => support_primes q
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq))) (fun _ => 41) (by decide +kernel)
  · exact OMA.R_oeis_a325480_R1.mem_S_of_dvd_prod (by decide) (insert 79 support37)
      (by decide +kernel) (fun q hq => support_primes q
        (Finset.mem_insert_of_mem hq)) (fun _ => 41) (by decide +kernel)
  · exact OMA.R_oeis_a325480_R1.mem_S_of_dvd_prod (by decide) (insert 2213 (insert 79 support37))
      (by decide +kernel) support_primes (fun _ => 41) (by decide +kernel)

/-- The three largest window lengths in the problem have the same maximum. -/
theorem largest_three (n : ℕ) (hl : 37 ≤ n) (hu : n ≤ 39) : IsGreatest (S n) 2175 := by
  refine ⟨attained n hl hu, ?_⟩
  intro m hm
  interval_cases n
  · exact largest_bound (i := 34) (by decide) (by decide) hm
  · exact largest_bound (i := 35) (by decide) (by decide) hm
  · exact largest_bound (i := 36) (by decide) (by decide) hm

end A325480Modular.Star

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2.H4 :=
  A325480Modular.Star.all_seeds A325480Modular.Star.exhaust
