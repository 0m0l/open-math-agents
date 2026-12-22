import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-! Erdős #1052, core 3^13: a verified exhaustive dyadic-window search (parametric engine, namespace C13); the search runs in the kernel, cut into chunks c<i> / g<i>. -/

namespace C13

/-- Search tree of composite values with a divisor witness. -/
inductive Tr where
  | e : Tr
  | n : Tr → Nat → Nat → Tr → Tr

def Tr.mem (v : Nat) : Tr → Bool
  | .e => false
  | .n l k _ r => if v == k then true else if v < k then Tr.mem v l else Tr.mem v r

def Tr.ok : Tr → Bool
  | .e => true
  | .n l k w r => (1 < w && w < k && k % w == 0) && Tr.ok l && Tr.ok r

def lcmUpTo : Nat → Nat
  | 0 => 1
  | f+1 => Nat.lcm (f+1) (lcmUpTo f)

def SB : Nat := 4095
/-- lcm(1..4095), written out; `LS_eq` checks it -/
def LS : Nat := 15387534408350567149103713484978124732444746125379805004476971435979172511803707825859280820038431294144575580507457442919191797500294718765889545608859222206521130466900293387865686178340009161674666819982089523043835462128422016511988178647232804918725448146735046181923298697059795573520910473864255788954298629468720224345514287056596541096128141260811570684861058282288145503386466341921611510267888721987391383342522794363868915031274757972243038160121256632322662525425157017575761051822681927590260715099906272268392540287399772707447658106576532853695753737324974247015506989887421164886664263809793636532511687920718394043680776936191762080456390529239986601823862869108416248465349726572977430335676800070661802175378233189835005080877764817399105328469197485228477073883947479441673771966754159040588223689010518519215068974465087369595907971658188728868007602217338273764508305410391727885128674240828641912698034725534894044553132197089341937191111387845980601531582038852791385410230037830356230784067126523146746677919942406937937182680068003181196413105005006449779340058123259203949900501484744022074555122486314104530624481946560183597617814875930433205370854703740492859143675779153174576142299803695283147952056752259349950376785835974956858939891067478744965526607331478779764507890694474219711654044293122268224307170242886705138319557074601348952699258214617105065526369237167368927548911889984378652152122110181361722790561163811802636330571112174965800583928563475940340131870593759819350931589914786771762351528679054321610612460032817644429969966856516530207980489669078553860234536490302255322403022670722513822672657095445444063298522644080125214257341776116800379644635550729607333101506718370895215590420329557158279633620622537998547651217631571200000

def isComp (t : Tr) (v : Nat) : Bool := (SB < v && Nat.gcd v LS != 1) || t.mem v

/-- The data of one piece: members known from the premises, primes known not to divide `n`,
the members whose parent is not identified, and the two lists of the tail bound. -/
structure Dat where
  inn : List Nat
  out : List Nat
  op0 : List Nat
  ML : List Nat
  LL : List Nat
  /-- the 3-budget: sum of v3(p+1) over P is at most E -/
  E : Nat
  /-- Wmin = wmn / wmd ≤ W(P) -/
  wmn : Nat
  wmd : Nat
  /-- Wmax = upn / upd > W(P) -/
  upn : Nat
  upd : Nat

structure Cand where
  v : Nat
  j : Nat
  l : List Nat

structure St where
  wn : Nat
  wd : Nat
  used : Nat
  opens : List Nat
  xs : List Nat
deriving DecidableEq

def B64 : Nat := 18446744073709551616
def M128 : Nat := 340282366920938463463374607431768211455

def condV (D : Dat) (t : Tr) (N v : Nat) : Bool :=
  v + 1 < 2 * N && !isComp t v && !D.inn.contains v && !D.out.contains v

def mkC (D : Dat) (t : Tr) (N lam j : Nat) (acc : List Cand) (p : Nat × List Nat) : List Cand :=
  let b := lam * p.1
  let tt := Nat.log2 (N / b)
  let v := (b <<< (tt + 1)) - 1
  if condV D t N v then { v := v, j := j, l := p.2 } :: acc else acc

/-- all subset products of `os` (times d) bounded via `B`, fed to `mkC` -/
noncomputable def enumS (D : Dat) (t : Tr) (N lam j : Nat) (os : List Nat) :
    Nat → Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → Nat → List Nat → List Cand → List Cand)
    (fun _ d l acc => mkC D t N lam j acc (d, l))
    (fun o _ ih B d l acc =>
      if o ≤ B then ih (B / o) (o * d) (o :: l) (ih B d l acc) else ih B d l acc)
    os

/-- candidates for j = j0, j0+1, ..., j0 + f (lam = 3^j0) -/
noncomputable def genJ (D : Dat) (t : Tr) (N : Nat) (os : List Nat) (f : Nat) :
    Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih j lam acc =>
      if lam < N then ih (j+1) (3*lam) (enumS D t N lam j os ((N-1) / lam) 1 [] acc) else acc)
    f

def ins (c : Cand) : List Cand → List Cand
  | [] => [c]
  | d :: ds => if c.v ≤ d.v then c :: d :: ds else d :: ins c ds

def srt : List Cand → List Cand
  | [] => []
  | c :: cs => ins c (srt cs)

noncomputable def gen (D : Dat) (t : Tr) (N : Nat) (s : St) : List Cand :=
  srt (genJ D t N s.opens (D.E - s.used + 1) 0 1 [])

/-- first value of the list whose prime list contains `o`, else `cap` -/
def pm (o cap : Nat) : List Cand → Nat
  | [] => cap
  | c :: L => if c.l.contains o then c.v else pm o cap L

/-- least element `≥ p` of the sorted list, else `max p 2^64` -/
def nxt (p : Nat) : List Nat → Nat
  | [] => max p B64
  | y :: ys => if p ≤ y then y else nxt p ys

/-- the ledger part of the tail: `k` successive admissible values from `p` -/
def lb (LL : List Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | p, k+1 => nxt p LL :: lb LL (nxt p LL + 1) k

/-- window data of the tail: the ledger factors `lw`, a suffix `ll` of `LL` (only values below the
window were dropped), the Mersenne values `ml` of the window -/
structure Aux where
  lw : List Nat
  ll : List Nat
  ml : List Nat
  /-- (∏ (x+1), ∏ (x-1)) over `ml` -/
  mlp : Nat × Nat
  /-- cumulative products over the prefixes of `lw` -/
  lwc : List (Nat × Nat)

def pN (a : List Nat) : Nat := (a.map (fun x => x + 1)).prod
def pD (a : List Nat) : Nat := (a.map (fun x => x - 1)).prod

/-- prefix products: entry `k` is `(n * ∏_{i<k} (x_i+1), d * ∏_{i<k} (x_i-1))` -/
def cum : List Nat → Nat → Nat → List (Nat × Nat)
  | [], n, d => [(n, d)]
  | x :: xs, n, d => (n, d) :: cum xs (n * (x + 1)) (d * (x - 1))

def mkAux (lw ll ml : List Nat) : Aux := ⟨lw, ll, ml, (pN ml, pD ml), cum lw 1 1⟩

def aux0 (D : Dat) (M : Nat) : Aux := mkAux (lb D.LL M D.E) D.LL (D.ML.filter (fun x => decide (M ≤ x)))

def nextAux (D : Dat) (w : Aux) (M : Nat) : Aux :=
  mkAux (lb (w.ll.dropWhile (fun x => decide (x < M))) M D.E) (w.ll.dropWhile (fun x => decide (x < M)))
    (D.ML.filter (fun x => decide (M ≤ x)))

/-- (∏ (pm o + 1), ∏ (pm o - 1)) over the opens, one pass -/
def tcA (cap : Nat) (L : List Cand) : List Nat → Nat → Nat → Nat × Nat
  | [], n, d => (n, d)
  | o :: os, n, d => tcA cap L os (n * (pm o cap L + 1)) (d * (pm o cap L - 1))

/-- the arguments `x` of the factors `β(x) = (x+1)/(x-1)` of the tail bound -/
def args (D : Dat) (s : St) (pos N : Nat) (L : List Cand) (lw : Aux) : List Nat :=
  s.opens.map (fun o => pm o (2 * N - 1) L) ++ lw.ml ++ lw.lw.take (D.E - s.used)

def lowKill (D : Dat) (s : St) (pos N : Nat) (L : List Cand) (lw : Aux) : Bool :=
  s.wn * (pN (args D s pos N L lw) * (max pos M128 + 1)) * D.wmd <
    D.wmn * s.wd * (pD (args D s pos N L lw) * (max pos M128 - 3))

/-- the same test as `lowKill`, computed from the window data (equal under `AuxOK`) -/
def lowKill2 (D : Dat) (s : St) (pos N : Nat) (L : List Cand) (w : Aux) : Bool :=
  s.wn * ((tcA (2 * N - 1) L s.opens 1 1).1 * w.mlp.1 * (w.lwc.getD (D.E - s.used) (0, 0)).1 *
      (max pos M128 + 1)) * D.wmd <
    D.wmn * s.wd * ((tcA (2 * N - 1) L s.opens 1 1).2 * w.mlp.2 *
      (w.lwc.getD (D.E - s.used) (0, 0)).2 * (max pos M128 - 3))

def valid (D : Dat) (s : St) (c : Cand) : Bool :=
  c.l.all (fun o => s.opens.contains o) && c.j ≤ D.E - s.used

def insC (s : St) (c : Cand) : St :=
  { wn := s.wn * (c.v + 1), wd := s.wd * c.v, used := s.used + c.j,
    opens := s.opens.filter (fun o => !c.l.contains o) ++ [c.v], xs := c.v :: s.xs }

/-- W(X) ≥ Wmax -/
def upKill (D : Dat) (s : St) : Bool := D.upn * s.wd ≤ D.upd * s.wn

structure Cut where
  N : Nat
  xs : List Nat

def v3 : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, m => if m % 3 == 0 then v3 f (m / 3) + 1 else 0

def stStep (s : St) (x : Nat) : St :=
  { wn := s.wn * (x + 1), wd := s.wd * x, used := s.used + v3 64 (x + 1),
    opens := s.opens.filter (fun o => (x + 1) % o != 0) ++ [x], xs := x :: s.xs }

def st0 (D : Dat) : St :=
  { wn := (D.inn.map (fun x => x + 1)).prod, wd := D.inn.prod,
    used := (D.inn.map (fun x => v3 64 (x + 1))).sum, opens := D.op0, xs := [] }

/-- state from the inserted primes, listed newest first -/
def stOf (D : Dat) (xs : List Nat) : St := xs.reverse.foldl stStep (st0 D)

/-- the branch where candidate `c` is put into the set -/
def inc (D : Dat) (ih : Nat → Nat → St → List Cand → Aux → List Cut → Option (List Cut))
    (N : Nat) (s : St) (c : Cand) (L' : List Cand) (lw : Aux) (cs : List Cut) :
    Option (List Cut) :=
  if valid D s c then
    (if upKill D (insC s c) then some cs
     else ih N (c.v + 1) (insC s c) (L'.filter (valid D (insC s c))) lw cs)
  else some cs

/-- one step of the search, given the recursive call `ih` -/
noncomputable def step (D : Dat) (t : Tr)
    (ih : Nat → Nat → St → List Cand → Aux → List Cut → Option (List Cut))
    (N pos : Nat) (s : St) (L : List Cand) (lw : Aux) (cs : List Cut) : Option (List Cut) :=
  match L with
  | [] =>
    if lowKill2 D s pos N [] lw then some cs else
    match cs with
    | c :: cs' =>
      if 2 * N - 1 == c.N && s.xs == c.xs then (if s == stOf D c.xs then some cs' else none)
      else ih (2 * N - 1) (2 * N - 1) s (gen D t (2 * N - 1) s) (nextAux D lw (2 * N - 1)) cs
    | [] => ih (2 * N - 1) (2 * N - 1) s (gen D t (2 * N - 1) s) (nextAux D lw (2 * N - 1)) cs
  | c :: L' =>
    if c.v < pos then ih N pos s L' lw cs else
    if lowKill2 D s pos N (c :: L') lw then some cs else
    match inc D ih N s c L' lw cs with
    | none => none
    | some cs1 => ih N (c.v + 1) s L' lw cs1

noncomputable def dfs (D : Dat) (t : Tr) (fuel : Nat) :
    Nat → Nat → St → List Cand → Aux → List Cut → Option (List Cut) :=
  Nat.rec (motive := fun _ => Nat → Nat → St → List Cand → Aux → List Cut → Option (List Cut))
    (fun _ _ _ _ _ _ => none) (fun _ ih => step D t ih) fuel

noncomputable def checkCut (D : Dat) (t : Tr) (fuel : Nat) (c : Cut) (cs : List Cut) : Bool :=
  let s := stOf D c.xs
  match dfs D t fuel c.N c.N s (gen D t c.N s) (aux0 D c.N) cs with
  | some [] => true
  | _ => false

/-- the certificate checks on the data, run once -/
def mersOK (D : Dat) (t : Tr) : Bool :=
  (List.range 128).all (fun s => 2 ^ s - 1 < 5 || D.ML.contains (2 ^ s - 1) || isComp t (2 ^ s - 1))

def ledOK (D : Dat) (t : Tr) : Bool :=
  (List.range D.E).all (fun j => (List.range 64).all (fun s =>
    B64 ≤ 3 ^ (j + 1) * 2 ^ (s + 1) - 1 || D.LL.contains (3 ^ (j + 1) * 2 ^ (s + 1) - 1) ||
      isComp t (3 ^ (j + 1) * 2 ^ (s + 1) - 1)))

def sortedOK : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: r => x ≤ y && sortedOK (y :: r)

def dataOK (D : Dat) (t : Tr) : Bool :=
  Tr.ok t && mersOK D t && ledOK D t && sortedOK D.LL && D.LL.all (fun x => decide (x < B64))


/- Part A: elementary facts about the computable checker. -/

theorem tr_sound : ∀ (t : Tr), Tr.ok t = true → ∀ v, Tr.mem v t = true → ¬ v.Prime := by
  intro t
  induction t with
  | e => intro _ v h; simp [Tr.mem] at h
  | n l k w r ihl ihr =>
    intro hok v hm hp
    simp only [Tr.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hl⟩, hr⟩ := hok
    simp only [Tr.mem] at hm
    by_cases hv : v = k
    · subst hv
      have hdvd : w ∣ v := Nat.dvd_of_mod_eq_zero h3
      rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
    · simp only [beq_iff_eq, hv, if_false] at hm
      split_ifs at hm
      · exact ihl hl v hm hp
      · exact ihr hr v hm hp

theorem lcm_prime : ∀ n p : ℕ, p.Prime → p ∣ lcmUpTo n → p ≤ n := by
  intro n
  induction n with
  | zero => intro p hp h; simp [lcmUpTo] at h; exact absurd h hp.ne_one
  | succ f ih =>
    intro p hp h
    simp only [lcmUpTo] at h
    have h2 : p ∣ (f + 1) * lcmUpTo f := h.trans (Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
    · exact Nat.le_of_dvd (by omega) h3
    · exact (ih p hp h3).trans (by omega)

theorem LS_eq : LS = lcmUpTo SB := by decide +kernel

theorem isComp_sound (t : Tr) (ht : Tr.ok t = true) (v : ℕ) (h : isComp t v = true) :
    ¬ v.Prime := by
  intro hp
  simp only [isComp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · apply h2
    rcases (Nat.coprime_or_dvd_of_prime hp LS) with hc | hd
    · exact hc
    · rw [LS_eq] at hd
      exact absurd (lcm_prime SB v hp hd) (by omega)
  · exact tr_sound t ht v h hp

/- insertion sort -/

theorem mem_ins (c : Cand) : ∀ (L : List Cand) (x : Cand), x ∈ ins c L ↔ x = c ∨ x ∈ L := by
  intro L
  induction L with
  | nil => intro x; simp [ins]
  | cons d ds ih =>
    intro x
    simp only [ins]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

theorem mem_srt : ∀ (L : List Cand) (x : Cand), x ∈ srt L ↔ x ∈ L := by
  intro L
  induction L with
  | nil => intro x; simp [srt]
  | cons c cs ih => intro x; simp [srt, mem_ins, ih]

theorem sorted_ins (c : Cand) : ∀ (L : List Cand), L.Pairwise (fun a b => a.v ≤ b.v) →
    (ins c L).Pairwise (fun a b => a.v ≤ b.v) := by
  intro L
  induction L with
  | nil => intro _; simp [ins]
  | cons d ds ih =>
    intro h
    rw [List.pairwise_cons] at h
    simp only [ins]
    split_ifs with hcd
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hcd
      · exact hcd.trans (h.1 y hy)
    · rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro y hy
      rcases (mem_ins c ds y).mp hy with rfl | hy
      · omega
      · exact h.1 y hy

theorem sorted_srt : ∀ (L : List Cand), (srt L).Pairwise (fun a b => a.v ≤ b.v) := by
  intro L
  induction L with
  | nil => simp [srt]
  | cons c cs ih => exact sorted_ins c _ ih

/- candidate construction -/

/-- the value built from `b = lam * d` in the window starting at `N` -/
def mkV (N b : ℕ) : ℕ := (b <<< (Nat.log2 (N / b) + 1)) - 1

theorem mem_mkC (D : Dat) (t : Tr) (N lam j : ℕ) (acc : List Cand) (p : ℕ × List ℕ) (c : Cand) :
    c ∈ mkC D t N lam j acc p ↔ c ∈ acc ∨
      (condV D t N (mkV N (lam * p.1)) = true ∧ c = { v := mkV N (lam * p.1), j := j, l := p.2 }) := by
  unfold mkC
  simp only [mkV]
  split_ifs with h
  · simp only [List.mem_cons]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl h1
    · rintro (h1 | ⟨_, h1⟩)
      · exact Or.inr h1
      · exact Or.inl h1
  · constructor
    · intro h1; exact Or.inl h1
    · rintro (h1 | ⟨h2, _⟩)
      · exact h1
      · exact absurd h2 h

theorem mkC_mono (D : Dat) (t : Tr) (N lam j : ℕ) (acc : List Cand) (p : ℕ × List ℕ) (c : Cand)
    (h : c ∈ acc) : c ∈ mkC D t N lam j acc p := (mem_mkC D t N lam j acc p c).mpr (Or.inl h)

/-- the shape of `mkV`: b * 2^i with N < b * 2^i -/
theorem mkV_spec (N b : ℕ) (hb : 0 < b) :
    ∃ i, 1 ≤ i ∧ mkV N b + 1 = b * 2 ^ i ∧ N < b * 2 ^ i ∧ i = Nat.log2 (N / b) + 1 := by
  refine ⟨Nat.log2 (N / b) + 1, by omega, ?_, ?_, rfl⟩
  · unfold mkV
    rw [Nat.shiftLeft_eq]
    have : 0 < b * 2 ^ (Nat.log2 (N / b) + 1) := Nat.mul_pos hb (Nat.pow_pos (by norm_num))
    omega
  · have h1 : N / b < 2 ^ (Nat.log2 (N / b) + 1) := Nat.lt_log2_self
    have h2 : N / b + 1 ≤ 2 ^ (Nat.log2 (N / b) + 1) := h1
    have h3 : N < b * (N / b + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.lt_div_mul_add (a := N) hb
      linarith [Nat.mul_comm b (N / b)]
    calc N < b * (N / b + 1) := h3
      _ ≤ b * 2 ^ (Nat.log2 (N / b) + 1) := Nat.mul_le_mul_left _ h2

theorem mkV_lo (N b : ℕ) (hb : 0 < b) (hbN : b ≤ N) :
    b * 2 ^ Nat.log2 (N / b) ≤ N := by
  have hq : N / b ≠ 0 := by
    have := Nat.div_pos hbN hb; omega
  have h1 := Nat.log2_self_le hq
  calc b * 2 ^ Nat.log2 (N / b) ≤ b * (N / b) := Nat.mul_le_mul_left _ h1
    _ ≤ N := Nat.mul_div_le N b

/-- uniqueness: a value b * 2^a in (N, 2N) is the mkV value -/
theorem mkV_eq (N b a : ℕ) (hb : 0 < b) (hbN : b ≤ N) (h1 : N < b * 2 ^ a) (h2 : b * 2 ^ a < 2 * N) :
    mkV N b + 1 = b * 2 ^ a := by
  obtain ⟨i, hi1, hiv, hhi, hi⟩ := mkV_spec N b hb
  have hlo : b * 2 ^ (i - 1) ≤ N := by rw [hi, Nat.add_sub_cancel]; exact mkV_lo N b hb hbN
  rw [hiv]
  rcases lt_trichotomy a i with h | h | h
  · exfalso
    have : b * 2 ^ a ≤ b * 2 ^ (i - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  · rw [h]
  · exfalso
    have : b * 2 ^ (i + 1) ≤ b * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ] at this
    nlinarith

/- Part B: the candidate generator. -/

theorem enumS_nil (D : Dat) (t : Tr) (N lam j B d : ℕ) (l : List ℕ) (acc : List Cand) :
    enumS D t N lam j [] B d l acc = mkC D t N lam j acc (d, l) := rfl

theorem enumS_cons (D : Dat) (t : Tr) (N lam j o : ℕ) (os : List ℕ) (B d : ℕ) (l : List ℕ) (acc : List Cand) :
    enumS D t N lam j (o :: os) B d l acc =
      if o ≤ B then enumS D t N lam j os (B / o) (o * d) (o :: l) (enumS D t N lam j os B d l acc)
      else enumS D t N lam j os B d l acc := rfl

theorem enumS_mono (D : Dat) (t : Tr) (N lam j : ℕ) : ∀ (os : List ℕ) (B d : ℕ) (l : List ℕ) (acc : List Cand)
    (c : Cand), c ∈ acc → c ∈ enumS D t N lam j os B d l acc := by
  intro os
  induction os with
  | nil => intro B d l acc c h; exact mkC_mono _ _ _ _ _ _ _ _ h
  | cons o os ih =>
    intro B d l acc c h
    rw [enumS_cons]
    split_ifs
    · exact ih _ _ _ _ c (ih _ _ _ _ c h)
    · exact ih _ _ _ _ c h

theorem enumS_origin (D : Dat) (t : Tr) (N lam j : ℕ) (O : ℕ → Prop) : ∀ (os : List ℕ) (B d : ℕ) (l : List ℕ)
    (acc : List Cand) (c : Cand), (∀ o ∈ os, O o) → d = l.prod → (∀ o ∈ l, O o) →
    c ∈ enumS D t N lam j os B d l acc →
    c ∈ acc ∨ ∃ l' : List ℕ, (∀ o ∈ l', O o) ∧ c ∈ mkC D t N lam j [] (l'.prod, l') := by
  intro os
  induction os with
  | nil =>
    intro B d l acc c _ hd hl h
    rw [enumS_nil, mem_mkC] at h
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr ⟨l, hl, ?_⟩
      rw [mem_mkC]; exact Or.inr (hd ▸ h)
  | cons o os ih =>
    intro B d l acc c hos hd hl h
    have hos' : ∀ x ∈ os, O x := fun x hx => hos x (List.mem_cons_of_mem _ hx)
    rw [enumS_cons] at h
    split_ifs at h
    · rcases ih _ _ _ _ c hos' (by simp [hd]) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hos _ List.mem_cons_self
          · exact hl x hx) h with h | h
      · exact ih _ _ _ _ c hos' hd hl h
      · exact Or.inr h
    · exact ih _ _ _ _ c hos' hd hl h

theorem enumS_complete (D : Dat) (t : Tr) (N lam j : ℕ) : ∀ (os : List ℕ) (B d : ℕ) (l : List ℕ)
    (acc : List Cand) (S : Finset ℕ), (∀ o ∈ os, 0 < o) → (∀ o ∈ S, o ∈ os) →
    ∏ o ∈ S, o ≤ B → condV D t N (mkV N (lam * (d * ∏ o ∈ S, o))) = true →
    ∃ c ∈ enumS D t N lam j os B d l acc, c.v = mkV N (lam * (d * ∏ o ∈ S, o)) := by
  intro os
  induction os with
  | nil =>
    intro B d l acc S _ hS _ hc
    have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by simpa using hS x hx)
    subst hS0
    simp only [Finset.prod_empty, Nat.mul_one] at hc ⊢
    refine ⟨_, (mem_mkC D t N lam j acc (d, l) _).mpr (Or.inr ⟨hc, rfl⟩), rfl⟩
  | cons o os ih =>
    intro B d l acc S hpos hS hB hc
    have hpos' : ∀ x ∈ os, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ho : 0 < o := hpos o List.mem_cons_self
    rw [enumS_cons]
    by_cases hoS : o ∈ S
    · have hsplit : ∏ x ∈ S, x = o * ∏ x ∈ S.erase o, x := (Finset.mul_prod_erase S (fun x => x) hoS).symm
      have hS' : ∀ x ∈ S.erase o, x ∈ os := by
        intro x hx
        have hxo := Finset.ne_of_mem_erase hx
        rcases List.mem_cons.mp (hS x (Finset.mem_of_mem_erase hx)) with h | h
        · exact absurd h hxo
        · exact h
      have hP1 : 1 ≤ ∏ x ∈ S.erase o, x := by
        apply Nat.one_le_iff_ne_zero.mpr
        rw [Finset.prod_ne_zero_iff]
        intro x hx; have := hpos' x (hS' x hx); omega
      have hoB : o ≤ B := by rw [hsplit] at hB; nlinarith
      rw [if_pos hoB]
      have hB' : ∏ x ∈ S.erase o, x ≤ B / o := by
        rw [Nat.le_div_iff_mul_le ho]; rw [hsplit] at hB; linarith [Nat.mul_comm o (∏ x ∈ S.erase o, x)]
      have he : lam * (d * ∏ x ∈ S, x) = lam * (o * d * ∏ x ∈ S.erase o, x) := by
        rw [hsplit]; ring
      rw [he] at hc ⊢
      exact ih _ _ _ _ _ hpos' hS' hB' hc
    · have hS' : ∀ x ∈ S, x ∈ os := by
        intro x hx
        rcases List.mem_cons.mp (hS x hx) with h | h
        · exact absurd (h ▸ hx) hoS
        · exact h
      obtain ⟨c, hc1, hc2⟩ := ih B d l acc S hpos' hS' hB hc
      split_ifs
      · exact ⟨c, enumS_mono D t N lam j os _ _ _ _ c hc1, hc2⟩
      · exact ⟨c, hc1, hc2⟩

theorem genJ_zero (D : Dat) (t : Tr) (N : ℕ) (os : List ℕ) (j lam : ℕ) (acc : List Cand) :
    genJ D t N os 0 j lam acc = acc := rfl

theorem genJ_succ (D : Dat) (t : Tr) (N : ℕ) (os : List ℕ) (f j lam : ℕ) (acc : List Cand) :
    genJ D t N os (f + 1) j lam acc =
      if lam < N then genJ D t N os f (j + 1) (3 * lam) (enumS D t N lam j os ((N - 1) / lam) 1 [] acc)
      else acc := rfl

theorem genJ_mono (D : Dat) (t : Tr) (N : ℕ) (os : List ℕ) : ∀ (f j lam : ℕ) (acc : List Cand) (c : Cand),
    c ∈ acc → c ∈ genJ D t N os f j lam acc := by
  intro f
  induction f with
  | zero => intro j lam acc c h; exact h
  | succ f ih =>
    intro j lam acc c h
    rw [genJ_succ]
    split_ifs
    · exact ih _ _ _ c (enumS_mono _ _ _ _ _ _ _ _ _ _ c h)
    · exact h

theorem genJ_origin (D : Dat) (t : Tr) (N : ℕ) (os : List ℕ) (O : ℕ → Prop) (hos : ∀ o ∈ os, O o) :
    ∀ (f j : ℕ) (acc : List Cand) (c : Cand), c ∈ genJ D t N os f j (3 ^ j) acc →
    c ∈ acc ∨ ∃ j' l', (∀ o ∈ l', O o) ∧ c ∈ mkC D t N (3 ^ j') j' [] (l'.prod, l') := by
  intro f
  induction f with
  | zero => intro j acc c h; exact Or.inl h
  | succ f ih =>
    intro j acc c h
    rw [genJ_succ] at h
    split_ifs at h
    · rw [show 3 * 3 ^ j = 3 ^ (j + 1) by ring] at h
      rcases ih _ _ c h with h | h
      · rcases enumS_origin D t N (3 ^ j) j O os _ 1 [] acc c hos rfl (by simp) h with h | ⟨l', hl', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, l', hl', h⟩
      · exact Or.inr h
    · exact Or.inl h

theorem genJ_complete (D : Dat) (t : Tr) (N : ℕ) (os : List ℕ) (V j' : ℕ)
    (hE : ∀ acc0 : List Cand, ∃ c ∈ enumS D t N (3 ^ j') j' os ((N - 1) / 3 ^ j') 1 [] acc0, c.v = V)
    (hj' : 3 ^ j' < N) :
    ∀ (f j : ℕ) (acc : List Cand), j ≤ j' → j' < j + f → ∃ c ∈ genJ D t N os f j (3 ^ j) acc, c.v = V := by
  intro f
  induction f with
  | zero => intro j acc h1 h2; omega
  | succ f ih =>
    intro j acc h1 h2
    rw [genJ_succ]
    have hlt : 3 ^ j < N := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) h1) hj'
    rw [if_pos hlt, show 3 * 3 ^ j = 3 ^ (j + 1) by ring]
    by_cases hj : j = j'
    · subst hj
      obtain ⟨c, hc, hv⟩ := hE acc
      exact ⟨c, genJ_mono _ _ _ _ _ _ _ _ c hc, hv⟩
    · exact ih (j + 1) _ (by omega) (by omega)


/-- what the window list guarantees about each of its entries -/
def Honest (D : Dat) (X : Finset ℕ) (N : ℕ) (c : Cand) : Prop :=
  N ≤ c.v ∧ c.v + 1 < 2 * N ∧ c.v ∉ D.inn ∧ c.v ∉ D.out ∧ (∀ o ∈ c.l, o ∈ X) ∧
  ∃ i, 1 ≤ i ∧ c.v + 1 = 2 ^ i * (3 ^ c.j * c.l.prod)

theorem honest_mono {D : Dat} {X Y : Finset ℕ} (h : X ⊆ Y) {N : ℕ} {c : Cand} (hc : Honest D X N c) :
    Honest D Y N c :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun o ho => h (hc.2.2.2.2.1 o ho), hc.2.2.2.2.2⟩

theorem honest_of_mkC (D : Dat) (t : Tr) (X : Finset ℕ) (N j : ℕ) (l : List ℕ) (c : Cand)
    (hX : ∀ o ∈ l, o ∈ X) (hpos : ∀ o ∈ l, 0 < o) (h : c ∈ mkC D t N (3 ^ j) j [] (l.prod, l)) :
    Honest D X N c := by
  rw [mem_mkC] at h
  rcases h with h | ⟨hc, rfl⟩
  · simp at h
  have hb : 0 < 3 ^ j * l.prod := Nat.mul_pos (Nat.pow_pos (by norm_num)) (List.prod_pos hpos)
  obtain ⟨i, hi1, hiv, hN, _⟩ := mkV_spec N (3 ^ j * l.prod) hb
  simp only [condV, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ := hc
  refine ⟨by simp only; omega, h1, ?_, ?_, hX, i, hi1, ?_⟩
  · simpa using h2
  · simpa using h3
  · simp only; rw [hiv]; ring

theorem gen_honest (D : Dat) (t : Tr) (X : Finset ℕ) (N : ℕ) (s : St) (hX : ∀ o ∈ s.opens, o ∈ X)
    (hpos : ∀ o ∈ s.opens, 0 < o) : ∀ c ∈ gen D t N s, Honest D X N c := by
  intro c hc
  unfold gen at hc
  rw [mem_srt] at hc
  rcases genJ_origin D t N s.opens (fun o => o ∈ X ∧ 0 < o) (fun o ho => ⟨hX o ho, hpos o ho⟩)
      _ 0 [] c (by simpa using hc) with h | ⟨j', l', hl', h⟩
  · simp at h
  · exact honest_of_mkC D t X N j' l' c (fun o ho => (hl' o ho).1) (fun o ho => (hl' o ho).2) h

theorem gen_sorted (D : Dat) (t : Tr) (N : ℕ) (s : St) :
    (gen D t N s).Pairwise (fun a b => a.v ≤ b.v) :=
  sorted_srt _

/- Part C: the semantic invariant. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le B_step B_anti one_add_le_B path_bound
  tail_bound two_pow_of_no_odd_prime prod_le_pow_of_card B_nonneg)

/-- The facts about the set `P` of simple odd primes of `n` (other than 3) that the search uses,
for the piece data `D`. -/
structure Ctx (D : Dat) (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  ne2 : ∀ p ∈ P, p ≠ 2
  ne3 : ∀ p ∈ P, p ≠ 3
  child : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P
  uniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  sqf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  inn : ∀ x ∈ D.inn, x ∈ P
  innd : D.inn.Nodup
  out : ∀ x ∈ D.out, x ∉ P
  op0 : ∀ c ∈ D.inn, ∀ p ∈ P, p ∉ D.inn → c ∣ p + 1 → c ∈ D.op0
  op0X : ∀ o ∈ D.op0, o ∈ D.inn
  used0 : (D.inn.map (fun x => v3 64 (x + 1))).sum ≤ D.E
  ledger : ¬ 3 ^ (D.E + 1) ∣ ∏ p ∈ P, (p + 1)
  wlow : D.wmn * ∏ p ∈ P, p ≤ D.wmd * ∏ p ∈ P, (p + 1)
  whigh : D.upd * ∏ p ∈ P, (p + 1) < D.upn * ∏ p ∈ P, p

/-- The invariant of a search state `s` at position `pos` of the window `[N, 2N-1)`,
`X` being the set of primes of `P` decided to be in. -/
structure InvX (D : Dat) (P : Finset ℕ) (N pos : ℕ) (s : St) (X : Finset ℕ) : Prop where
  sub : X ⊆ P
  inX : ∀ x ∈ D.inn, x ∈ X
  below : ∀ p ∈ P, p < pos → p ∈ X
  small : ∀ x ∈ X, x < pos ∨ x ∈ D.inn
  wn : s.wn = ∏ x ∈ X, (x + 1)
  wd : s.wd = ∏ x ∈ X, x
  opn : ∀ c ∈ X, ∀ p ∈ P, p ∉ X → c ∣ p + 1 → c ∈ s.opens
  opX : ∀ o ∈ s.opens, o ∈ X
  used : s.used ≤ D.E
  led : ¬ 3 ^ (D.E - s.used + 1) ∣ ∏ p ∈ P \ X, (p + 1)
  hN : 5 ≤ N
  hpos : N ≤ pos
  hposN : pos + 1 ≤ 2 * N

/-- every prime of `P` not in `X` in `[pos, 2N-1)` is listed -/
def Cover (P X : Finset ℕ) (N pos : ℕ) (L : List Cand) : Prop :=
  ∀ p ∈ P, p ∉ X → pos ≤ p → p + 1 < 2 * N → ∃ c ∈ L, c.v = p

/-- a cut is good when no state of the invariant exists there -/
def Good (D : Dat) (c : Cut) : Prop :=
  ∀ P, Ctx D P → ∀ X, InvX D P c.N c.N (stOf D c.xs) X → False

section facts
variable {D : Dat} {P : Finset ℕ}

theorem Ctx.ge5 (hc : Ctx D P) {p : ℕ} (hp : p ∈ P) : 5 ≤ p := by
  have h1 := (hc.prime p hp).two_le
  have h2 := hc.ne2 p hp
  have h3 := hc.ne3 p hp
  by_contra h
  have h4 : p = 4 := by omega
  subst h4
  exact absurd (hc.prime 4 hp) (by norm_num)

theorem Ctx.odd (hc : Ctx D P) {p : ℕ} (hp : p ∈ P) : p % 2 = 1 :=
  Nat.odd_iff.mp ((hc.prime p hp).odd_of_ne_two (hc.ne2 p hp))

theorem InvX.prime (hc : Ctx D P) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX D P N pos s X)
    {x : ℕ} (hx : x ∈ X) : x.Prime ∧ x ≠ 2 ∧ x ≠ 3 :=
  ⟨hc.prime x (hi.sub hx), hc.ne2 x (hi.sub hx), hc.ne3 x (hi.sub hx)⟩

theorem InvX.notMem {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX D P N pos s X) {v : ℕ}
    (hv : pos ≤ v) (hin : v ∉ D.inn) : v ∉ X := by
  intro hx
  rcases hi.small v hx with h | h
  · omega
  · exact hin h

theorem dvd_prod_sdiff {X : Finset ℕ} {p : ℕ} (hp : p ∈ P) (hpX : p ∉ X) :
    p + 1 ∣ ∏ x ∈ P \ X, (x + 1) :=
  Finset.dvd_prod_of_mem (fun x => x + 1) (Finset.mem_sdiff.mpr ⟨hp, hpX⟩)

/-- a power of 3 dividing some `p + 1` with `p ∉ X` is within the ledger -/
theorem InvX.pow3_le {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX D P N pos s X) {p j : ℕ}
    (hp : p ∈ P) (hpX : p ∉ X) (hj : 3 ^ j ∣ p + 1) : j ≤ D.E - s.used := by
  by_contra h
  apply hi.led
  exact (Nat.pow_dvd_pow 3 (by omega)).trans (hj.trans (dvd_prod_sdiff hp hpX))

end facts

/- Part D: the window rule.  At the start of a window, every prime of P \ X in [N, 2N-1) is
in the generated list. -/

section window
variable {D : Dat} {P : Finset ℕ}

theorem gen_cover (t : Tr) (ht : Tr.ok t = true) (hc : Ctx D P) {N : ℕ} {s : St} {X : Finset ℕ}
    (hi : InvX D P N N s X) : Cover P X N N (gen D t N s) := by
  intro p hp hpX hNp hp2N
  have hpp := hc.prime p hp
  have hp2 := hc.ne2 p hp
  have hm0 : p + 1 ≠ 0 := by omega
  obtain ⟨a2, m1, hm1odd, hm⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hm10 : m1 ≠ 0 := by rintro rfl; simp at hm1odd
  obtain ⟨a3, m2, h3m2, hm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm10 3 (by norm_num)
  have hm20 : m2 ≠ 0 := by rintro rfl; exact hm10 (by simpa using hm1)
  have hm2odd : ¬ 2 ∣ m2 := by
    intro h
    have : 2 ∣ m1 := hm1 ▸ Dvd.dvd.mul_left h _
    exact (Nat.not_even_iff_odd.mpr hm1odd) (even_iff_two_dvd.mpr this)
  have hm2dvd : m2 ∣ p + 1 := by
    rw [hm, hm1]; exact ⟨2 ^ a2 * 3 ^ a3, by ring⟩
  -- every prime of m2 is open
  have hprim : ∀ c ∈ m2.primeFactors, c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∈ s.opens := by
    intro c hcm
    have hcp := Nat.prime_of_mem_primeFactors hcm
    have hcd := Nat.dvd_of_mem_primeFactors hcm
    have hc2 : c ≠ 2 := by rintro rfl; exact hm2odd hcd
    have hc3 : c ≠ 3 := by rintro rfl; exact h3m2 hcd
    have hcd' : c ∣ p + 1 := hcd.trans hm2dvd
    have hcP := hc.child p hp c hcp hc2 hc3 hcd'
    have h2c := two_mul_le hcp hc2 hpp hp2 hcd'
    have hcX : c ∈ X := hi.below c hcP (by omega)
    exact ⟨hcp, hc2, hc3, hi.opn c hcX p hp hpX hcd'⟩
  have hsq : Squarefree m2 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxd : x ∣ m2 := (Dvd.intro _ rfl).trans hxx
    by_cases hx2 : x = 2
    · subst hx2; exact hm2odd hxd
    by_cases hx3 : x = 3
    · subst hx3; exact h3m2 hxd
    exact hc.sqf x hx hx2 hx3 p hp (hxx.trans hm2dvd)
  have hprod : ∏ c ∈ m2.primeFactors, c = m2 := Nat.prod_primeFactors_of_squarefree hsq
  -- the 2-part is at least 2
  have ha2 : 1 ≤ a2 := by
    rcases Nat.eq_zero_or_pos a2 with h | h
    · subst h
      have hodd := hc.odd hp
      rw [pow_zero, one_mul] at hm
      have : (p + 1) % 2 = 1 := by rw [hm]; exact Nat.odd_iff.mp hm1odd
      omega
    · exact h
  set b := 3 ^ a3 * m2 with hb
  have hbpos : 0 < b := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pos_of_ne_zero hm20)
  have hmb : p + 1 = b * 2 ^ a2 := by rw [hm, hm1, hb]; ring
  have hbN : 2 * b ≤ p + 1 := by
    rw [hmb]
    calc 2 * b = b * 2 ^ 1 := by ring
      _ ≤ b * 2 ^ a2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ha2)
  have hbN' : b ≤ N - 1 := by omega
  -- the ledger bound for j = a3
  have hj : a3 ≤ D.E - s.used := hi.pow3_le hp hpX (by rw [hm, hm1]; exact ⟨2 ^ a2 * m2, by ring⟩)
  have h3N : 3 ^ a3 < N := by
    have : 3 ^ a3 ≤ b := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm20)
    omega
  -- the value built from b is p
  have hv : mkV N (3 ^ a3 * (1 * ∏ c ∈ m2.primeFactors, c)) = p := by
    rw [hprod, Nat.one_mul, ← hb]
    have := mkV_eq N b a2 hbpos (by omega) (by omega) (by omega)
    omega
  have hcond : condV D t N p = true := by
    have h31 : p ∉ D.inn := fun h => hpX (hi.inX p h)
    have h61 : p ∉ D.out := fun h => hc.out p h hp
    have hcomp : isComp t p = false := by
      by_contra h
      exact isComp_sound t ht p (by simpa using h) hpp
    simp [condV, hp2N, h31, h61, hcomp]
  have hE : ∀ acc0 : List Cand, ∃ c ∈ enumS D t N (3 ^ a3) a3 s.opens ((N - 1) / 3 ^ a3) 1 [] acc0,
      c.v = p := by
    intro acc0
    have hopos : ∀ o ∈ s.opens, 0 < o := fun o ho => (hi.prime hc (hi.opX o ho)).1.pos
    have hS : ∀ o ∈ m2.primeFactors, o ∈ s.opens := fun o ho => (hprim o ho).2.2.2
    have hB : ∏ o ∈ m2.primeFactors, o ≤ (N - 1) / 3 ^ a3 := by
      rw [hprod, Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))]
      rw [Nat.mul_comm]; exact hbN'
    obtain ⟨c, hc1, hc2⟩ := enumS_complete D t N (3 ^ a3) a3 s.opens _ 1 [] acc0 m2.primeFactors
      hopos hS hB (by rw [hv]; exact hcond)
    exact ⟨c, hc1, hc2.trans hv⟩
  obtain ⟨c, hc1, hc2⟩ := genJ_complete D t N s.opens p a3 hE h3N (D.E - s.used + 1) 0 [] (by omega)
    (by omega)
  refine ⟨c, ?_, hc2⟩
  unfold gen
  rw [mem_srt]
  simpa using hc1

end window

/- Part E: the tail bound and the kill rules. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)

/-- (x+1)/(x-3) -/
def bt3 (x : ℕ) : ℚ := ((x : ℚ) + 1) / ((x : ℚ) - 3)

/-- β(x) = (x+1)/(x-1) -/
def bt (x : ℕ) : ℚ := ((x : ℚ) + 1) / ((x : ℚ) - 1)

theorem bt_one {x : ℕ} (hx : 2 ≤ x) : (1 : ℚ) ≤ bt x := by
  have : (2 : ℚ) ≤ x := by exact_mod_cast hx
  unfold bt; rw [le_div_iff₀ (by linarith)]; linarith

theorem bt_nonneg {x : ℕ} (hx : 2 ≤ x) : (0 : ℚ) ≤ bt x := le_trans (by norm_num) (bt_one hx)

theorem bt_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : bt b ≤ bt a := B_anti ha hab

theorem one_le_listprod (f : ℕ → ℚ) : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ f x) → 1 ≤ (l.map f).prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.prod_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    nlinarith

theorem finprod_le_listprod (f : ℕ → ℚ) : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ f x) →
    ∏ x ∈ l.toFinset, f x ≤ (l.map f).prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    have ha := h a List.mem_cons_self
    have hl : ∀ x ∈ l, 1 ≤ f x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := ih hl
    have h3 := one_le_listprod f l hl
    rw [List.toFinset_cons, List.map_cons, List.prod_cons]
    by_cases hm : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem hm]
      nlinarith
    · rw [Finset.prod_insert hm]
      have h4 : 0 ≤ ∏ x ∈ l.toFinset, f x :=
        Finset.prod_nonneg (fun x hx => le_trans (by norm_num) (hl x (List.mem_toFinset.mp hx)))
      nlinarith

theorem subprod_le_listprod (f : ℕ → ℚ) (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ f x) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x ∈ l) : ∏ x ∈ S, f x ≤ (l.map f).prod := by
  refine le_trans ?_ (finprod_le_listprod f l hl)
  have hsub : S ⊆ l.toFinset := fun x hx => List.mem_toFinset.mpr (hS x hx)
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ x ∈ l.toFinset \ S, f x := by
    rw [← Finset.prod_map_toList]
    apply one_le_listprod
    intro x hx
    exact hl x (List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1)
  have h2 : 0 ≤ ∏ x ∈ S, f x :=
    Finset.prod_nonneg (fun x hx => le_trans (by norm_num) (hl x (hS x hx)))
  nlinarith

/- the first value containing an open prime -/

theorem pm_le (o cap : ℕ) : ∀ (L : List Cand) (c : Cand), L.Pairwise (fun a b => a.v ≤ b.v) →
    c ∈ L → o ∈ c.l → pm o cap L ≤ c.v := by
  intro L
  induction L with
  | nil => intro c _ h; simp at h
  | cons d L ih =>
    intro c hs hc ho
    rw [List.pairwise_cons] at hs
    unfold pm
    split_ifs with hd
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact le_refl _
      · exact hs.1 c hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd (List.contains_iff_mem.mpr ho) (by simpa using hd)
      · exact ih c hs.2 hc ho

theorem pm_le_cap (o cap : ℕ) : ∀ (L : List Cand), (∀ c ∈ L, c.v ≤ cap) → pm o cap L ≤ cap := by
  intro L
  induction L with
  | nil => intro _; simp [pm]
  | cons d L ih =>
    intro h
    unfold pm
    split_ifs
    · exact h d List.mem_cons_self
    · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem pm_ge (o cap a : ℕ) : ∀ (L : List Cand), (∀ c ∈ L, a ≤ c.v) → a ≤ cap → a ≤ pm o cap L := by
  intro L
  induction L with
  | nil => intro _ h; simpa [pm] using h
  | cons d L ih =>
    intro h hcap
    unfold pm
    split_ifs
    · exact h d List.mem_cons_self
    · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) hcap

/- the ledger list -/

theorem nxt_ge (p : ℕ) : ∀ (l : List ℕ), p ≤ nxt p l := by
  intro l
  induction l with
  | nil => simp [nxt]
  | cons y ys ih =>
    unfold nxt
    split_ifs with h
    · exact h
    · exact ih

theorem sorted_head : ∀ (y : ℕ) (ys : List ℕ), sortedOK (y :: ys) = true → ∀ x ∈ ys, y ≤ x := by
  intro y ys
  induction ys generalizing y with
  | nil => intro _ x hx; simp at hx
  | cons z zs ihz =>
    intro hs x hx
    simp only [sortedOK, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs.1
    · exact hs.1.trans (ihz z hs.2 x hx)

theorem nxt_le (p q : ℕ) : ∀ (l : List ℕ), sortedOK l = true → (∀ x ∈ l, x < B64) →
    (q ∈ l ∨ B64 ≤ q) → p ≤ q → nxt p l ≤ q := by
  intro l
  induction l with
  | nil =>
    intro _ _ hq hpq
    rcases hq with hq | hq
    · simp at hq
    · simp only [nxt]; omega
  | cons y ys ih =>
    intro hs hb hq hpq
    have hys : sortedOK ys = true := by
      cases ys with
      | nil => rfl
      | cons z zs => simp only [sortedOK, Bool.and_eq_true] at hs; exact hs.2
    have hyle : ∀ x ∈ ys, y ≤ x := sorted_head y ys hs
    unfold nxt
    split_ifs with h
    · rcases hq with hq | hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact le_refl _
        · exact hyle q hq
      · have := hb y List.mem_cons_self; omega
    · apply ih hys (fun x hx => hb x (List.mem_cons_of_mem _ hx)) _ hpq
      rcases hq with hq | hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · exact Or.inl hq
      · exact Or.inr hq

theorem lb_ge (l : List ℕ) : ∀ (k p x : ℕ), x ∈ lb l p k → p ≤ x := by
  intro k
  induction k with
  | zero => intro p x h; simp [lb] at h
  | succ k ih =>
    intro p x h
    simp only [lb, List.mem_cons] at h
    rcases h with rfl | h
    · exact nxt_ge p l
    · have := ih _ x h; have := nxt_ge p l; omega

theorem lb_take (l : List ℕ) : ∀ (k m p : ℕ), k ≤ m → (lb l p m).take k = lb l p k := by
  intro k
  induction k with
  | zero => intro m p _; simp [lb]
  | succ k ih =>
    intro m p hkm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [lb, List.take_succ_cons]
    rw [ih m' _ (by omega)]

theorem lb_bound (l : List ℕ) (hs : sortedOK l = true) (hb : ∀ x ∈ l, x < B64) :
    ∀ (k p : ℕ) (Q : Finset ℕ), 2 ≤ p → Q.card ≤ k → (∀ q ∈ Q, p ≤ q ∧ (q ∈ l ∨ B64 ≤ q)) →
    ∏ q ∈ Q, bt q ≤ ((lb l p k).map bt).prod := by
  intro k
  induction k with
  | zero =>
    intro p Q _ hQ _
    have hQ0 : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hQ0]; simp [lb]
  | succ k ih =>
    intro p Q hp hQ hq
    simp only [lb, List.map_cons, List.prod_cons]
    set x := nxt p l with hx
    have hpx : p ≤ x := nxt_ge p l
    have hrest : 1 ≤ ((lb l (x + 1) k).map bt).prod :=
      one_le_listprod bt _ (fun y hy => bt_one (by have := lb_ge l k _ y hy; omega))
    rcases Q.eq_empty_or_nonempty with hQe | hQn
    · rw [hQe, Finset.prod_empty]
      have := bt_one (by omega : 2 ≤ x)
      nlinarith
    obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image Q id hQn
    have hxq : x ≤ q0 := nxt_le p q0 l hs hb (hq q0 hq0).2 (hq q0 hq0).1
    rw [← Finset.mul_prod_erase Q bt hq0]
    have h1 : bt q0 ≤ bt x := bt_anti (by omega) hxq
    have h2 : ∏ q ∈ Q.erase q0, bt q ≤ ((lb l (x + 1) k).map bt).prod := by
      apply ih (x + 1) _ (by omega)
      · rw [Finset.card_erase_of_mem hq0]; omega
      · intro q hqe
        have hqQ := Finset.mem_of_mem_erase hqe
        have hne := Finset.ne_of_mem_erase hqe
        have := hmin q hqQ
        simp only [id] at this
        exact ⟨by omega, (hq q hqQ).2⟩
    have h3 : 0 ≤ ∏ q ∈ Q.erase q0, bt q :=
      Finset.prod_nonneg (fun q hqe => bt_nonneg (by
        have := (hq q (Finset.mem_of_mem_erase hqe)).1; omega))
    have h4 : 0 ≤ bt x := bt_nonneg (by omega)
    calc bt q0 * ∏ q ∈ Q.erase q0, bt q ≤ bt x * ∏ q ∈ Q.erase q0, bt q :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ bt x * ((lb l (x + 1) k).map bt).prod := mul_le_mul_of_nonneg_left h2 h4

/- the window data -/

def AuxOK (D : Dat) (N : ℕ) (w : Aux) : Prop :=
  w.lw = lb D.LL N D.E ∧ (∀ p, N ≤ p → nxt p w.ll = nxt p D.LL) ∧
    w.ml = D.ML.filter (fun x => decide (N ≤ x))

theorem nxt_drop (M p : ℕ) (hp : M ≤ p) : ∀ (l : List ℕ),
    nxt p (l.dropWhile (fun x => decide (x < M))) = nxt p l := by
  intro l
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases hy : y < M
    · rw [List.dropWhile_cons_of_pos (by simpa using hy), ih]
      have : ¬ p ≤ y := by omega
      simp [nxt, this]
    · rw [List.dropWhile_cons_of_neg (by simpa using hy)]

theorem lb_congr (M : ℕ) (l1 l2 : List ℕ) (h : ∀ q, M ≤ q → nxt q l1 = nxt q l2) :
    ∀ (k p : ℕ), M ≤ p → lb l1 p k = lb l2 p k := by
  intro k
  induction k with
  | zero => intro p _; rfl
  | succ k ih =>
    intro p hp
    simp only [lb]
    rw [h p hp, ih _ (by have := nxt_ge p l2; omega)]

theorem auxOK0 (D : Dat) (N : ℕ) : AuxOK D N (aux0 D N) := ⟨rfl, fun _ _ => rfl, rfl⟩

theorem auxOK_next {D : Dat} {N M : ℕ} {w : Aux} (h : AuxOK D N w) (hNM : N ≤ M) :
    AuxOK D M (nextAux D w M) := by
  have hll : ∀ q, M ≤ q → nxt q (w.ll.dropWhile (fun x => decide (x < M))) = nxt q D.LL := by
    intro q hq
    rw [nxt_drop M q hq]
    exact h.2.1 q (by omega)
  refine ⟨?_, hll, rfl⟩
  exact lb_congr M _ _ hll D.E M (le_refl _)

/- the data checks -/

theorem dataOK_parts {D : Dat} {t : Tr} (h : dataOK D t = true) :
    Tr.ok t = true ∧ mersOK D t = true ∧ ledOK D t = true ∧ sortedOK D.LL = true ∧
      ∀ x ∈ D.LL, x < B64 := by
  simp only [dataOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem mers_mem {D : Dat} {t : Tr} (hd : dataOK D t = true) {m s : ℕ} (hm : m.Prime) (h5 : 5 ≤ m)
    (hs : m + 1 = 2 ^ s) (hlt : m < M128) : m ∈ D.ML := by
  obtain ⟨ht, hmo, _⟩ := dataOK_parts hd
  have hs128 : s < 128 := by
    by_contra h
    have : 2 ^ 128 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold M128 at hlt; omega
  have hm' : m = 2 ^ s - 1 := by omega
  simp only [mersOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hmo
  rcases hmo s hs128 with (h | h) | h
  · omega
  · rw [hm']; exact List.contains_iff_mem.mp h
  · exact absurd hm (hm' ▸ isComp_sound t ht _ h)

theorem led_adm {D : Dat} {t : Tr} (hd : dataOK D t = true) {m s j : ℕ} (hm : m.Prime)
    (hs : 1 ≤ s) (hj : 1 ≤ j) (hj13 : j ≤ D.E) (he : m + 1 = 2 ^ s * 3 ^ j) :
    m ∈ D.LL ∨ B64 ≤ m := by
  obtain ⟨ht, _, hle, _⟩ := dataOK_parts hd
  by_cases hs64 : s ≤ 64
  · simp only [ledOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hle
    have hm' : m = 3 ^ (j - 1 + 1) * 2 ^ (s - 1 + 1) - 1 := by
      rw [Nat.sub_add_cancel hj, Nat.sub_add_cancel hs]; rw [Nat.mul_comm]; omega
    rcases hle (j - 1) (by omega) (s - 1) (by omega) with (h | h) | h
    · right; rw [hm']; exact h
    · left; rw [hm']; exact List.contains_iff_mem.mp h
    · exact absurd hm (hm' ▸ isComp_sound t ht _ h)
  · right
    have h1 : 2 ^ 65 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have : 2 ^ 65 ≤ 2 ^ s * 3 ^ j := le_trans h1 (Nat.le_mul_of_pos_right _ h2)
    unfold B64; omega

section kills
variable {D : Dat} {P : Finset ℕ}

theorem prime_mem_l {X : Finset ℕ} {N : ℕ} {c : Cand} (hc : Ctx D P) (hX : X ⊆ P)
    (hh : Honest D X N c) {o : ℕ} (ho : o.Prime) (ho2 : o ≠ 2) (ho3 : o ≠ 3) (hd : o ∣ c.v + 1) :
    o ∈ c.l := by
  obtain ⟨_, _, _, _, hl, i, _, heq⟩ := hh
  rw [heq] at hd
  rcases (Nat.Prime.dvd_mul ho).mp hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq ho Nat.prime_two).mp (ho.dvd_of_dvd_pow h)) ho2
  rcases (Nat.Prime.dvd_mul ho).mp h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq ho Nat.prime_three).mp (ho.dvd_of_dvd_pow h)) ho3
  obtain ⟨x, hx, hox⟩ := (Prime.dvd_prod_iff ho.prime).mp h
  have hxp := hc.prime x (hX (hl x hx))
  rw [(Nat.prime_dvd_prime_iff_eq ho hxp).mp hox]; exact hx

/-- the tail bound: W(P \ X) ≤ ∏ β(args) · (A+1)/(A-3), A = max pos (2^128 - 1) -/
theorem tail_le {t : Tr} (hd : dataOK D t = true) (hc : Ctx D P) {N pos : ℕ} {s : St}
    {X : Finset ℕ} {L : List Cand} {lw : Aux} (hi : InvX D P N pos s X)
    (hcov : Cover P X N pos L) (hhon : ∀ c ∈ L, Honest D X N c)
    (hsort : L.Pairwise (fun a b => a.v ≤ b.v)) (hlw : AuxOK D N lw) :
    ∏ x ∈ P \ X, (1 + 1 / (x : ℚ)) ≤
      ((args D s pos N L lw).map bt).prod * bt3 (max pos M128) := by
  classical
  obtain ⟨_, _, _, hLs, hLb⟩ := dataOK_parts hd
  have hpos5 : 5 ≤ pos := le_trans hi.hN hi.hpos
  have hN5 : 5 ≤ N := hi.hN
  set T := P \ X with hTdef
  have hT : ∀ t ∈ T, t ∈ P ∧ t ∉ X ∧ pos ≤ t := by
    intro t ht
    obtain ⟨htP, htX⟩ := Finset.mem_sdiff.mp ht
    refine ⟨htP, htX, ?_⟩
    by_contra h
    exact htX (hi.below t htP (by omega))
  have h0T : (0 : ℕ) ∉ T := fun h => Nat.not_prime_zero (hc.prime 0 (hT 0 h).1)
  let g : ℕ → ℕ := fun p => if h : ∃ c ∈ T, c ∣ p + 1 then h.choose else 0
  have hg : ∀ p, (∃ c ∈ T, c ∣ p + 1) → g p ∈ T ∧ g p ∣ p + 1 := by
    intro p h; simp only [g, dif_pos h]; exact h.choose_spec
  have hgT : ∀ p, g p ∈ T → g p ∣ p + 1 := by
    intro p h
    by_cases hex : ∃ c ∈ T, c ∣ p + 1
    · exact (hg p hex).2
    · simp only [g, dif_neg hex] at h; exact absurd h h0T
  have hM : ∀ m ∈ T.filter (fun m => g m ∉ T), m ∈ T ∧ ¬ ∃ c ∈ T, c ∣ m + 1 := by
    intro m hm
    obtain ⟨hmT, hgm⟩ := Finset.mem_filter.mp hm
    exact ⟨hmT, fun hex => hgm (hg m hex).1⟩
  have key := path_bound g bt T.card T rfl
    (fun p hp => (hc.prime p (hT p hp).1).pos)
    (by
      intro p hp hgp
      have hcP := (hT _ hgp).1
      have := two_mul_le (hc.prime _ hcP) (hc.ne2 _ hcP) (hc.prime p (hT p hp).1) (hc.ne2 p (hT p hp).1)
        (hgT p hgp)
      have := (hc.prime _ hcP).two_le
      omega)
    (by
      intro p hp p' hp' hgp he
      have hcP := (hT _ hgp).1
      have h1 := hgT p hgp
      have h2 : g p ∣ p' + 1 := he ▸ hgT p' (he ▸ hgp)
      exact hc.uniq _ (hc.prime _ hcP) (hc.ne2 _ hcP) (hc.ne3 _ hcP) p (hT p hp).1 p' (hT p' hp').1 h1 h2)
    (fun p hp => one_add_le_B (hc.prime p (hT p hp).1).two_le)
    (by
      intro p hp hgp
      have hcP := (hT _ hgp).1
      exact B_step (hc.prime _ hcP).two_le
        (two_mul_le (hc.prime _ hcP) (hc.ne2 _ hcP) (hc.prime p (hT p hp).1) (hc.ne2 p (hT p hp).1)
          (hgT p hgp)))
  refine key.trans ?_
  set M := T.filter (fun m => g m ∉ T) with hMdef
  have hMT : ∀ m ∈ M, m ∈ P ∧ m ∉ X ∧ pos ≤ m := fun m hm => hT m (hM m hm).1
  have hβ0 : ∀ m ∈ M, 0 ≤ bt m := fun m hm => bt_nonneg (by have := (hMT m hm).2.2; omega)
  rw [← Finset.prod_filter_mul_prod_filter_not M (fun m => ∃ c ∈ X, c ∣ m + 1)]
  set M1 := M.filter (fun m => ∃ c ∈ X, c ∣ m + 1)
  set Mr := M.filter (fun m => ¬ ∃ c ∈ X, c ∣ m + 1)
  rw [← Finset.prod_filter_mul_prod_filter_not Mr (fun m => 3 ∣ m + 1)]
  set M2 := Mr.filter (fun m => 3 ∣ m + 1)
  set M3 := Mr.filter (fun m => ¬ 3 ∣ m + 1)
  rw [← Finset.prod_filter_mul_prod_filter_not M3 (fun m => m < M128)]
  set M3a := M3.filter (fun m => m < M128)
  set M3b := M3.filter (fun m => ¬ m < M128)
  have hM1M : ∀ m ∈ M1, m ∈ M := fun m hm => (Finset.mem_filter.mp hm).1
  have hMrM : ∀ m ∈ Mr, m ∈ M := fun m hm => (Finset.mem_filter.mp hm).1
  have hM2M : ∀ m ∈ M2, m ∈ Mr := fun m hm => (Finset.mem_filter.mp hm).1
  have hM3M : ∀ m ∈ M3, m ∈ Mr := fun m hm => (Finset.mem_filter.mp hm).1
  have hM3aM : ∀ m ∈ M3a, m ∈ M3 := fun m hm => (Finset.mem_filter.mp hm).1
  have hM3bM : ∀ m ∈ M3b, m ∈ M3 := fun m hm => (Finset.mem_filter.mp hm).1
  -- a leaf has no odd prime factor other than 3 in m + 1
  have hnoc : ∀ m ∈ Mr, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ m + 1 → c = 3 := by
    intro m hm c hcp hc2 hcd
    by_contra hc3
    obtain ⟨hmM, hnX⟩ := Finset.mem_filter.mp hm
    have hmT := hMT m hmM
    have hcP := hc.child m hmT.1 c hcp hc2 hc3 hcd
    by_cases hcX : c ∈ X
    · exact hnX ⟨c, hcX, hcd⟩
    · exact (hM m hmM).2 ⟨c, Finset.mem_sdiff.mpr ⟨hcP, hcX⟩, hcd⟩
  -- (1) non-leaves
  set cap := 2 * N - 1 with hcap
  have hpm5 : ∀ o, 5 ≤ pm o cap L := fun o =>
    pm_ge o cap 5 L (fun c hc' => le_trans hN5 (hhon c hc').1) (by omega)
  have b1 : ∏ m ∈ M1, bt m ≤ ((s.opens.map (fun o => pm o cap L)).map bt).prod := by
    have hex : ∀ m ∈ M1, ∃ c ∈ X, c ∣ m + 1 := fun m hm => (Finset.mem_filter.mp hm).2
    let φ : ℕ → ℕ := fun m => if h : ∃ c ∈ X, c ∣ m + 1 then h.choose else 0
    have hφ : ∀ m ∈ M1, φ m ∈ X ∧ φ m ∣ m + 1 := by
      intro m hm; simp only [φ, dif_pos (hex m hm)]; exact (hex m hm).choose_spec
    have hφo : ∀ m ∈ M1, φ m ∈ s.opens := fun m hm =>
      hi.opn _ (hφ m hm).1 m (hMT m (hM1M m hm)).1 (hMT m (hM1M m hm)).2.1 (hφ m hm).2
    have hpmle : ∀ m ∈ M1, pm (φ m) cap L ≤ m := by
      intro m hm
      obtain ⟨hmP, hmX, hposm⟩ := hMT m (hM1M m hm)
      obtain ⟨hop, ho2, ho3⟩ := hi.prime hc (hφ m hm).1
      by_cases hm2 : m + 1 < 2 * N
      · obtain ⟨c, hcL, hcv⟩ := hcov m hmP hmX hposm hm2
        have hol := prime_mem_l hc hi.sub (hhon c hcL) hop ho2 ho3 (by rw [hcv]; exact (hφ m hm).2)
        have := pm_le (φ m) cap L c hsort hcL hol
        omega
      · have := pm_le_cap (φ m) cap L (fun c hc' => by have := (hhon c hc').2.1; omega)
        omega
    calc ∏ m ∈ M1, bt m ≤ ∏ m ∈ M1, bt (pm (φ m) cap L) :=
          Finset.prod_le_prod (fun m hm => hβ0 m (hM1M m hm))
            (fun m hm => bt_anti (by have := hpm5 (φ m); omega) (hpmle m hm))
      _ = ∏ o ∈ M1.image φ, bt (pm o cap L) := by
          rw [Finset.prod_image]
          intro m hm m' hm' he
          have hcX := (hφ m hm).1
          obtain ⟨hcp, hc2, hc3⟩ := hi.prime hc hcX
          exact hc.uniq _ hcp hc2 hc3 m (hMT m (hM1M m hm)).1 m' (hMT m' (hM1M m' hm')).1
            (hφ m hm).2 (he ▸ (hφ m' hm').2)
      _ ≤ ((s.opens.map (fun o => pm o cap L)).map bt).prod := by
          rw [List.map_map]
          exact subprod_le_listprod _ s.opens (fun x _ => bt_one (by have := hpm5 x; omega)) _
            (fun o ho => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ho; exact hφo m hm)
  -- (2) ledger leaves
  have b2 : ∏ m ∈ M2, bt m ≤ ((lw.lw.take (D.E - s.used)).map bt).prod := by
    rw [hlw.1, lb_take D.LL _ _ _ (by omega)]
    apply lb_bound D.LL hLs hLb (D.E - s.used) N M2 (by omega)
    · by_contra hcard
      apply hi.led
      have h1 : 3 ^ M2.card ∣ ∏ m ∈ M2, (m + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ (fun m hm => (Finset.mem_filter.mp hm).2)
      have h2 : ∏ m ∈ M2, (m + 1) ∣ ∏ p ∈ P \ X, (p + 1) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (fun m hm => (hM m (hMrM m (hM2M m hm))).1)
      exact (Nat.pow_dvd_pow 3 (by omega)).trans (h1.trans h2)
    · intro m hm
      have hmr := hM2M m hm
      have h3 : 3 ∣ m + 1 := (Finset.mem_filter.mp hm).2
      obtain ⟨hmP, hmX, hposm⟩ := hMT m (hMrM m hmr)
      have hmp := hc.prime m hmP
      refine ⟨by have := hi.hpos; omega, ?_⟩
      obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := m + 1) (z := 3) (by omega)
        (fun c hcp hc2 hcd => hnoc m hmr c hcp hc2 hcd)
      have hj : 1 ≤ j := by
        by_contra hj0
        have : j = 0 := by omega
        rw [this, pow_zero, Nat.mul_one] at he
        rw [he] at h3
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
          (Nat.prime_three.dvd_of_dvd_pow h3)
        omega
      have hk : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, pow_zero, Nat.one_mul] at he
        have h2 : 2 ∣ m + 1 := by have := hc.odd hmP; omega
        rw [he] at h2
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
          (Nat.prime_two.dvd_of_dvd_pow h2)
        omega
      have hj13 : j ≤ D.E := by
        have := hi.pow3_le hmP hmX (by rw [he]; exact Dvd.intro_left _ rfl)
        omega
      exact led_adm hd hmp hk hj hj13 he
  -- (3) Mersenne leaves
  have hform : ∀ m ∈ M3, ∃ k, m + 1 = 2 ^ k := by
    intro m hm
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hcd
    have := hnoc m (hM3M m hm) c hcp hc2 hcd
    subst this
    exact (Finset.mem_filter.mp hm).2 hcd
  have b3a : ∏ m ∈ M3a, bt m ≤ ((lw.ml).map bt).prod := by
    rw [hlw.2.2]
    apply subprod_le_listprod bt _ (fun x hx => bt_one (by
      have := (List.mem_filter.mp hx).2; simp only [decide_eq_true_eq] at this; omega))
    intro m hm
    have hm3 := hM3aM m hm
    have hlt : m < M128 := (Finset.mem_filter.mp hm).2
    obtain ⟨hmP, _, hposm⟩ := hMT m (hMrM m (hM3M m hm3))
    obtain ⟨k, hk⟩ := hform m hm3
    rw [List.mem_filter]
    exact ⟨mers_mem hd (hc.prime m hmP) (hc.ge5 hmP) hk hlt, by have := hi.hpos; simp; omega⟩
  have b3b : ∏ m ∈ M3b, bt m ≤ bt3 (max pos M128) := by
    apply tail_bound M3b.card M3b (max pos M128) rfl (by unfold M128; omega)
    · intro m hm
      have hge : ¬ m < M128 := (Finset.mem_filter.mp hm).2
      have := (hMT m (hMrM m (hM3M m (hM3bM m hm)))).2.2
      omega
    · intro a ha b hb hab
      obtain ⟨k1, hk1⟩ := hform a (hM3bM a ha)
      obtain ⟨k2, hk2⟩ := hform b (hM3bM b hb)
      have hk : k1 < k2 := by
        by_contra h
        have : 2 ^ k2 ≤ 2 ^ k1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by norm_num) hk
      rw [pow_succ] at this
      omega
  have n1 : 0 ≤ ∏ m ∈ M1, bt m := Finset.prod_nonneg (fun m hm => hβ0 m (hM1M m hm))
  have n2 : 0 ≤ ∏ m ∈ M2, bt m := Finset.prod_nonneg (fun m hm => hβ0 m (hMrM m (hM2M m hm)))
  have n3a : 0 ≤ ∏ m ∈ M3a, bt m :=
    Finset.prod_nonneg (fun m hm => hβ0 m (hMrM m (hM3M m (hM3aM m hm))))
  have n3b : 0 ≤ ∏ m ∈ M3b, bt m :=
    Finset.prod_nonneg (fun m hm => hβ0 m (hMrM m (hM3M m (hM3bM m hm))))
  have p1 : 0 ≤ ((s.opens.map (fun o => pm o cap L)).map bt).prod :=
    le_trans (by norm_num) (one_le_listprod bt _ (fun x hx => bt_one (by
      obtain ⟨o, _, rfl⟩ := List.mem_map.mp hx; have := hpm5 o; omega)))
  have p2 : 0 ≤ ((lw.lw.take (D.E - s.used)).map bt).prod := le_trans n2 b2
  have p3 : 0 ≤ ((lw.ml).map bt).prod := le_trans n3a b3a
  have hargs : ((args D s pos N L lw).map bt).prod =
      ((s.opens.map (fun o => pm o cap L)).map bt).prod *
        ((lw.ml).map bt).prod * ((lw.lw.take (D.E - s.used)).map bt).prod := by
    simp only [args, List.map_append, List.prod_append, hcap]
  rw [hargs]
  have e1 := mul_le_mul b3a b3b n3b p3
  have e2 := mul_le_mul b2 e1 (mul_nonneg n3a n3b) p2
  have e3 := mul_le_mul b1 e2 (mul_nonneg n2 (mul_nonneg n3a n3b)) p1
  calc (∏ m ∈ M1, bt m) * ((∏ m ∈ M2, bt m) * ((∏ m ∈ M3a, bt m) * ∏ m ∈ M3b, bt m))
      ≤ _ := e3
    _ = _ := by ring

end kills

/- Part F: the kill rules. -/

theorem prod_bt : ∀ (a : List ℕ), (∀ x ∈ a, 2 ≤ x) →
    (a.map bt).prod = (pN a : ℚ) / (pD a : ℚ) ∧ 0 < pD a := by
  intro a
  induction a with
  | nil => intro _; simp [pN, pD]
  | cons x a ih =>
    intro h
    have hx := h x List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hpN : pN (x :: a) = (x + 1) * pN a := by simp [pN]
    have hpD : pD (x :: a) = (x - 1) * pD a := by simp [pD]
    refine ⟨?_, by rw [hpD]; exact Nat.mul_pos (by omega) h2⟩
    rw [List.map_cons, List.prod_cons, h1, hpN, hpD]
    have hx1 : ((x - 1 : ℕ) : ℚ) = (x : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hxq : (2 : ℚ) ≤ x := by exact_mod_cast hx
    have hd : (0 : ℚ) < pD a := by exact_mod_cast h2
    unfold bt
    push_cast
    rw [hx1, div_mul_div_comm]

theorem pN_append (a b : List ℕ) : pN (a ++ b) = pN a * pN b := by
  simp [pN, List.map_append, List.prod_append]

theorem pD_append (a b : List ℕ) : pD (a ++ b) = pD a * pD b := by
  simp [pD, List.map_append, List.prod_append]

theorem tcA_eq (cap : ℕ) (L : List Cand) : ∀ (os : List ℕ) (n d : ℕ),
    tcA cap L os n d = (n * pN (os.map (fun o => pm o cap L)), d * pD (os.map (fun o => pm o cap L))) := by
  intro os
  induction os with
  | nil => intro n d; simp [tcA, pN, pD]
  | cons o os ih =>
    intro n d
    rw [tcA, ih]
    simp only [List.map_cons, pN, pD, List.prod_cons, Prod.mk.injEq]
    constructor <;> ring

theorem cum_get : ∀ (l : List ℕ) (n d k : ℕ), k ≤ l.length →
    (cum l n d).getD k (0, 0) = (n * pN (l.take k), d * pD (l.take k)) := by
  intro l
  induction l with
  | nil => intro n d k hk; simp at hk; subst hk; simp [cum, pN, pD]
  | cons x l ih =>
    intro n d k hk
    cases k with
    | zero => simp [cum, pN, pD]
    | succ k =>
      simp only [cum, List.getD_cons_succ, List.take_succ_cons]
      rw [ih _ _ k (by simp at hk; omega)]
      simp only [pN, pD, List.map_cons, List.prod_cons, Prod.mk.injEq]
      constructor <;> ring

theorem lb_length (l : List ℕ) : ∀ (k p : ℕ), (lb l p k).length = k := by
  intro k
  induction k with
  | zero => intro p; rfl
  | succ k ih => intro p; simp [lb, ih]

def AuxOK2 (D : Dat) (N : ℕ) (w : Aux) : Prop :=
  AuxOK D N w ∧ w.mlp = (pN w.ml, pD w.ml) ∧ w.lwc = cum w.lw 1 1

theorem auxOK2_0 (D : Dat) (N : ℕ) : AuxOK2 D N (aux0 D N) := ⟨auxOK0 D N, rfl, rfl⟩

theorem auxOK2_next {D : Dat} {N M : ℕ} {w : Aux} (h : AuxOK2 D N w) (hNM : N ≤ M) :
    AuxOK2 D M (nextAux D w M) := ⟨auxOK_next h.1 hNM, rfl, rfl⟩

theorem lowKill2_imp {D : Dat} {N pos : ℕ} {s : St} {L : List Cand} {w : Aux} (hw : AuxOK2 D N w)
    (h : lowKill2 D s pos N L w = true) : lowKill D s pos N L w = true := by
  have hk : D.E - s.used ≤ w.lw.length := by rw [hw.1.1, lb_length]; omega
  simp only [lowKill2, lowKill, decide_eq_true_eq] at h ⊢
  rw [tcA_eq, hw.2.1, hw.2.2, cum_get _ _ _ _ hk] at h
  simp only [args, pN_append, pD_append]
  convert h using 1 <;> ring

section kills2
variable {D : Dat} {P : Finset ℕ}

theorem prod_split {X : Finset ℕ} (hX : X ⊆ P) (f : ℕ → ℕ) :
    ∏ p ∈ P, f p = (∏ x ∈ X, f x) * ∏ p ∈ P \ X, f p := by
  rw [← Finset.prod_sdiff hX, Nat.mul_comm]

theorem args_ge {t : Tr} {N pos : ℕ} {s : St} {X : Finset ℕ} {L : List Cand} {lw : Aux}
    (hi : InvX D P N pos s X) (hhon : ∀ c ∈ L, Honest D X N c) (hlw : AuxOK D N lw) :
    ∀ x ∈ args D s pos N L lw, 2 ≤ x := by
  have hN5 := hi.hN
  have hp := hi.hpos
  intro x hx
  simp only [args, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  rcases hx with (⟨o, _, rfl⟩ | hx) | hx
  · have := pm_ge o (2 * N - 1) 5 L (fun c hc' => le_trans hN5 (hhon c hc').1) (by omega)
    omega
  · rw [hlw.2.2] at hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    omega
  · rw [hlw.1] at hx
    have := lb_ge D.LL D.E N x (List.mem_of_mem_take hx)
    omega

theorem lowKill_false {t : Tr} (hd : dataOK D t = true) (hc : Ctx D P) {N pos : ℕ} {s : St}
    {X : Finset ℕ} {L : List Cand} {lw : Aux} (hi : InvX D P N pos s X)
    (hcov : Cover P X N pos L) (hhon : ∀ c ∈ L, Honest D X N c)
    (hsort : L.Pairwise (fun a b => a.v ≤ b.v)) (hlw : AuxOK D N lw)
    (h : lowKill D s pos N L lw = true) : False := by
  set a := args D s pos N L lw with ha
  set A := max pos M128 with hA
  have hA3 : M128 ≤ A := le_max_right _ _
  have hlk : s.wn * (pN a * (A + 1)) * D.wmd < D.wmn * s.wd * (pD a * (A - 3)) := by
    simpa [lowKill, ← ha, ← hA] using h
  have htail := tail_le hd hc hi hcov hhon hsort hlw
  rw [← ha, ← hA] at htail
  obtain ⟨hpr, hpD⟩ := prod_bt a (args_ge (t := t) hi hhon hlw)
  rw [hpr] at htail
  set C := ∏ x ∈ X, (x + 1)
  set B := ∏ x ∈ X, x
  set A' := ∏ p ∈ P \ X, (p + 1)
  set B' := ∏ p ∈ P \ X, p
  have hB'pos : 0 < B' := Finset.prod_pos (fun p hp => (hc.prime p (Finset.mem_sdiff.mp hp).1).pos)
  have hwl := hc.wlow
  rw [prod_split hi.sub, prod_split hi.sub (fun p => p + 1)] at hwl
  rw [hi.wn, hi.wd] at hlk
  have hWT : ∏ t ∈ P \ X, (1 + 1 / (t : ℚ)) = (A' : ℚ) / B' := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro t ht
    have : (t : ℚ) ≠ 0 := by
      have := (hc.prime t (Finset.mem_sdiff.mp ht).1).pos; positivity
    push_cast; field_simp
  rw [hWT] at htail
  have hA3' : ((A - 3 : ℕ) : ℚ) = (A : ℚ) - 3 := by
    rw [Nat.cast_sub (by unfold M128 at hA3; omega)]; simp
  have hAq : (M128 : ℚ) ≤ A := by exact_mod_cast hA3
  have hM : (5 : ℚ) ≤ M128 := by unfold M128; norm_num
  set U : ℚ := (pN a : ℚ) * ((A : ℚ) + 1)
  set V : ℚ := (pD a : ℚ) * ((A : ℚ) - 3)
  have hV : 0 < V := mul_pos (by exact_mod_cast hpD) (by linarith)
  have hUV : (pN a : ℚ) / (pD a : ℚ) * bt3 A = U / V := by
    simp only [U, V, bt3]; rw [div_mul_div_comm]
  rw [hUV, div_le_div_iff₀ (by exact_mod_cast hB'pos) hV] at htail
  have h1 : (D.wmn : ℚ) * B * B' ≤ D.wmd * C * A' := by
    have h1n : D.wmn * B * B' ≤ D.wmd * C * A' := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact hwl
    exact_mod_cast h1n
  have h3 : (C : ℚ) * U * D.wmd < D.wmn * B * V := by
    have := hlk
    simp only [U, V]; rw [← hA3']; exact_mod_cast hlk
  have e1 := mul_le_mul_of_nonneg_right h1 hV.le
  have e2 := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℚ) ≤ D.wmd * C)
  have e3 := mul_lt_mul_of_pos_right h3 (by exact_mod_cast hB'pos : (0 : ℚ) < B')
  nlinarith [e1, e2, e3]

theorem upKill_false (hc : Ctx D P) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX D P N pos s X)
    (h : upKill D s = true) : False := by
  have hup : D.upn * s.wd ≤ D.upd * s.wn := by simpa [upKill] using h
  rw [hi.wn, hi.wd] at hup
  have hwh := hc.whigh
  rw [prod_split hi.sub (fun p => p + 1), prod_split hi.sub (fun p => p)] at hwh
  have hle : ∏ p ∈ P \ X, p ≤ ∏ p ∈ P \ X, (p + 1) := Finset.prod_le_prod' (fun p _ => by omega)
  have e1 := Nat.mul_le_mul_right (∏ p ∈ P \ X, p) hup
  have e2 := Nat.mul_le_mul_left (D.upd * ∏ x ∈ X, (x + 1)) hle
  have : D.upn * ((∏ x ∈ X, x) * ∏ p ∈ P \ X, p) < D.upn * ((∏ x ∈ X, x) * ∏ p ∈ P \ X, p) :=
    calc D.upn * ((∏ x ∈ X, x) * ∏ p ∈ P \ X, p) = D.upn * (∏ x ∈ X, x) * ∏ p ∈ P \ X, p := by ring
      _ ≤ D.upd * (∏ x ∈ X, (x + 1)) * ∏ p ∈ P \ X, p := e1
      _ ≤ D.upd * (∏ x ∈ X, (x + 1)) * ∏ p ∈ P \ X, (p + 1) := e2
      _ = D.upd * ((∏ x ∈ X, (x + 1)) * ∏ p ∈ P \ X, (p + 1)) := by ring
      _ < _ := hwh
  exact lt_irrefl _ this

end kills2

/- Part G: one step of the search preserves the invariant; soundness of the search. -/

section search
variable {D : Dat} {P : Finset ℕ}

theorem honest_dvd {X : Finset ℕ} {N : ℕ} {c : Cand} (hh : Honest D X N c) :
    3 ^ c.j ∣ c.v + 1 ∧ ∀ o ∈ c.l, o ∣ c.v + 1 := by
  obtain ⟨_, _, _, _, _, i, _, heq⟩ := hh
  refine ⟨?_, fun o ho => ?_⟩
  · rw [heq]; exact ⟨2 ^ i * c.l.prod, by ring⟩
  · rw [heq]
    exact (List.dvd_prod ho).trans ⟨2 ^ i * 3 ^ c.j, by ring⟩

theorem valid_of_mem {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX D P N pos s X)
    {c : Cand} (hh : Honest D X N c) (hvP : c.v ∈ P) (hvX : c.v ∉ X) : valid D s c = true := by
  obtain ⟨h3, hl⟩ := honest_dvd hh
  have hj := hi.pow3_le hvP hvX h3
  unfold valid
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq]
  exact ⟨fun o ho => hi.opn o (hh.2.2.2.2.1 o ho) c.v hvP hvX (hl o ho), hj⟩

theorem ins_inv (hc : Ctx D P) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX D P N pos s X)
    {c : Cand} {L' : List Cand} (hh : Honest D X N c) (hvP : c.v ∈ P) (hposv : pos ≤ c.v)
    (hval : valid D s c = true) (hcov : Cover P X N pos (c :: L'))
    (hsort : (c :: L').Pairwise (fun a b => a.v ≤ b.v)) :
    InvX D P N (c.v + 1) (insC s c) (insert c.v X) ∧ Cover P (insert c.v X) N (c.v + 1) L' := by
  obtain ⟨hNv, hv2N, hvin, hvout, hlX, i, hi1, heq⟩ := hh
  have hvX : c.v ∉ X := hi.notMem hposv hvin
  obtain ⟨h3, hl⟩ := honest_dvd ⟨hNv, hv2N, hvin, hvout, hlX, i, hi1, heq⟩
  have hval' := hval
  unfold valid at hval'
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hval'
  have hjk : c.j ≤ D.E - s.used := hval'.2
  have hsort' := List.pairwise_cons.mp hsort
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi.hN, by have := hi.hpos; omega, by omega⟩, ?_⟩
  · exact Finset.insert_subset hvP hi.sub
  · intro x hx; exact Finset.mem_insert_of_mem (hi.inX x hx)
  · intro p hp hpv
    by_cases hpX : p ∈ X
    · exact Finset.mem_insert_of_mem hpX
    by_cases hpp : p < pos
    · exact Finset.mem_insert_of_mem (hi.below p hp hpp)
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX (by omega) (by omega)
    rcases List.mem_cons.mp hc' with rfl | hc'
    · rw [← hc'v]; exact Finset.mem_insert_self _ _
    · have := hsort'.1 c' hc'
      have : p = c.v := by omega
      rw [this]; exact Finset.mem_insert_self _ _
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · left; omega
    · rcases hi.small x hx with h | h
      · left; omega
      · right; exact h
  · simp only [insC]; rw [Finset.prod_insert hvX, hi.wn]; ring
  · simp only [insC]; rw [Finset.prod_insert hvX, hi.wd]; ring
  · intro o ho p hp hpX ho1
    simp only [insC]
    simp only [List.mem_append, List.mem_filter, List.mem_singleton]
    have hpX' : p ∉ X := fun h => hpX (Finset.mem_insert_of_mem h)
    have hpv : p ≠ c.v := fun h => hpX (h ▸ Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp ho with rfl | hoX
    · right; rfl
    · left
      refine ⟨hi.opn o hoX p hp hpX' ho1, ?_⟩
      have hol : o ∉ c.l := by
        intro hol
        obtain ⟨hop, ho2, ho3⟩ := hi.prime hc hoX
        exact hpv (hc.uniq o hop ho2 ho3 p hp c.v hvP ho1 (hl o hol))
      simpa using hol
  · intro o ho
    simp only [insC, List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨ho, _⟩ | ho
    · exact Finset.mem_insert_of_mem (hi.opX o ho)
    · rw [ho]; exact Finset.mem_insert_self _ _
  · simp only [insC]; have := hi.used; omega
  · simp only [insC]
    intro hdiv
    apply hi.led
    have hsd : P \ insert c.v X = (P \ X).erase c.v := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [hsd] at hdiv
    have hmem : c.v ∈ P \ X := Finset.mem_sdiff.mpr ⟨hvP, hvX⟩
    rw [← Finset.mul_prod_erase _ (fun x => x + 1) hmem]
    have : D.E - s.used + 1 = c.j + (D.E - (s.used + c.j) + 1) := by have := hi.used; omega
    rw [this, pow_add]
    exact mul_dvd_mul h3 hdiv
  · intro p hp hpX hvp hp2N
    have hpX' : p ∉ X := fun h => hpX (Finset.mem_insert_of_mem h)
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX' (by omega) hp2N
    rcases List.mem_cons.mp hc' with rfl | hc'
    · omega
    · exact ⟨c', hc', hc'v⟩

theorem skip_inv {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX D P N pos s X)
    {c : Cand} {L' : List Cand} (hh : Honest D X N c) (hposv : pos ≤ c.v) (hvP : c.v ∉ P)
    (hcov : Cover P X N pos (c :: L')) (hsort : (c :: L').Pairwise (fun a b => a.v ≤ b.v)) :
    InvX D P N (c.v + 1) s X ∧ Cover P X N (c.v + 1) L' := by
  have hsort' := List.pairwise_cons.mp hsort
  refine ⟨⟨hi.sub, hi.inX, ?_, ?_, hi.wn, hi.wd, hi.opn, hi.opX, hi.used, hi.led,
    hi.hN, by have := hi.hpos; omega, by have := hh.2.1; omega⟩, ?_⟩
  · intro p hp hpv
    by_cases hpX : p ∈ X
    · exact hpX
    by_cases hpp : p < pos
    · exact hi.below p hp hpp
    exfalso
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX (by omega) (by have := hh.2.1; omega)
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hvP (hc'v ▸ hp)
    · have := hsort'.1 c' hc'
      have : p = c.v := by omega
      exact hvP (this ▸ hp)
  · intro x hx
    rcases hi.small x hx with h | h
    · left; omega
    · right; exact h
  · intro p hp hpX hvp hp2N
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX (by omega) hp2N
    rcases List.mem_cons.mp hc' with rfl | hc'
    · omega
    · exact ⟨c', hc', hc'v⟩

theorem trans_inv {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX D P N pos s X)
    (hcov : Cover P X N pos []) : InvX D P (2 * N - 1) (2 * N - 1) s X := by
  have h5 := hi.hN
  have hp := hi.hpos
  have hpN := hi.hposN
  refine ⟨hi.sub, hi.inX, ?_, ?_, hi.wn, hi.wd, hi.opn, hi.opX, hi.used, hi.led,
    by omega, le_refl _, by omega⟩
  · intro p hpP hpv
    by_cases hpX : p ∈ X
    · exact hpX
    by_cases hpp : p < pos
    · exact hi.below p hpP hpp
    obtain ⟨c', hc', _⟩ := hcov p hpP hpX (by omega) (by omega)
    simp at hc'
  · intro x hx
    rcases hi.small x hx with h | h
    · left; omega
    · right; exact h

/-- the filtered rest of the list still covers, after an insertion -/
theorem cover_filter {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX D P N pos s X)
    {L : List Cand} (hcov : Cover P X N pos L) (hhon : ∀ c ∈ L, Honest D X N c) :
    Cover P X N pos (L.filter (valid D s)) := by
  intro p hp hpX hpp hp2
  obtain ⟨c, hcL, hcv⟩ := hcov p hp hpX hpp hp2
  refine ⟨c, List.mem_filter.mpr ⟨hcL, ?_⟩, hcv⟩
  exact valid_of_mem hi (hhon c hcL) (hcv ▸ hp) (hcv ▸ hpX)

theorem dfs_succ (t : Tr) (f N pos : ℕ) (s : St) (L : List Cand) (lw : Aux) (cs : List Cut) :
    dfs D t (f + 1) N pos s L lw cs = step D t (dfs D t f) N pos s L lw cs := rfl

section stepEq
variable (t : Tr) (ih : ℕ → ℕ → St → List Cand → Aux → List Cut → Option (List Cut))
  (N pos : ℕ) (s : St) (lw : Aux)

theorem step_nil_low (cs : List Cut) (h : lowKill2 D s pos N [] lw = true) :
    step D t ih N pos s [] lw cs = some cs := by simp [step, h]

theorem step_nil_nil (h : ¬ lowKill2 D s pos N [] lw = true) :
    step D t ih N pos s [] lw [] =
      ih (2 * N - 1) (2 * N - 1) s (gen D t (2 * N - 1) s) (nextAux D lw (2 * N - 1)) [] := by
  simp [step, h]

theorem step_nil_cons (c : Cut) (cs' : List Cut) (h : ¬ lowKill2 D s pos N [] lw = true)
    (r : List Cut) (hr : step D t ih N pos s [] lw (c :: cs') = some r) :
    (2 * N - 1 = c.N ∧ s = stOf D c.xs ∧ r = cs') ∨
      ih (2 * N - 1) (2 * N - 1) s (gen D t (2 * N - 1) s) (nextAux D lw (2 * N - 1)) (c :: cs') =
        some r := by
  unfold step at hr
  rw [if_neg h] at hr
  dsimp only at hr
  by_cases h1 : (2 * N - 1 == c.N && s.xs == c.xs) = true
  · rw [if_pos h1] at hr
    by_cases h2 : (s == stOf D c.xs) = true
    · rw [if_pos h2] at hr
      simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
      simp only [Option.some.injEq] at hr
      exact Or.inl ⟨h1.1, h2, hr.symm⟩
    · rw [if_neg h2] at hr; simp at hr
  · rw [if_neg h1] at hr; exact Or.inr hr

theorem step_cons_lt (c : Cand) (L' : List Cand) (cs : List Cut) (hlt : c.v < pos) :
    step D t ih N pos s (c :: L') lw cs = ih N pos s L' lw cs := by
  simp [step, hlt]

theorem step_cons_low (c : Cand) (L' : List Cand) (cs : List Cut) (hlt : ¬ c.v < pos)
    (h : lowKill2 D s pos N (c :: L') lw = true) :
    step D t ih N pos s (c :: L') lw cs = some cs := by
  simp [step, hlt, h]

theorem step_cons (c : Cand) (L' : List Cand) (cs : List Cut)
    (hlt : ¬ c.v < pos) (h : ¬ lowKill2 D s pos N (c :: L') lw = true) (r : List Cut)
    (hr : step D t ih N pos s (c :: L') lw cs = some r) :
    ∃ cs1, inc D ih N s c L' lw cs = some cs1 ∧ ih N (c.v + 1) s L' lw cs1 = some r := by
  simp only [step, h, hlt, if_false] at hr
  cases h1 : inc D ih N s c L' lw cs with
  | none => rw [h1] at hr; simp at hr
  | some cs1 => rw [h1] at hr; exact ⟨cs1, rfl, hr⟩

theorem inc_cases (c : Cand) (L' : List Cand) (cs cs1 : List Cut)
    (h : inc D ih N s c L' lw cs = some cs1) :
    (valid D s c = true ∧ upKill D (insC s c) = true ∧ cs1 = cs) ∨
    (valid D s c = true ∧ ih N (c.v + 1) (insC s c) (L'.filter (valid D (insC s c))) lw cs = some cs1) ∨
    (valid D s c = false ∧ cs1 = cs) := by
  unfold inc at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    exact Or.inl ⟨h1, h2, h.symm⟩
  · exact Or.inr (Or.inl ⟨h1, h⟩)
  · simp only [Option.some.injEq] at h
    exact Or.inr (Or.inr ⟨by simpa using h1, h.symm⟩)

end stepEq

theorem dfs_sub (t : Tr) : ∀ (fuel N pos : ℕ) (s : St) (L : List Cand) (lw : Aux) (cs r : List Cut),
    dfs D t fuel N pos s L lw cs = some r → ∀ c ∈ r, c ∈ cs := by
  intro fuel
  induction fuel with
  | zero => intro N pos s L lw cs r h; exact absurd h (by simp [dfs])
  | succ f ih =>
    intro N pos s L lw cs r h
    rw [dfs_succ] at h
    cases L with
    | nil =>
      by_cases hlow : lowKill2 D s pos N [] lw = true
      · rw [step_nil_low t _ N pos s lw cs hlow] at h
        simp only [Option.some.injEq] at h
        intro c hc; exact h ▸ hc
      cases cs with
      | nil => rw [step_nil_nil t _ N pos s lw hlow] at h; exact ih _ _ _ _ _ _ _ h
      | cons c0 cs' =>
        rcases step_nil_cons t _ N pos s lw c0 cs' hlow r h with ⟨_, _, hr⟩ | h
        · intro c hc; exact List.mem_cons_of_mem _ (hr ▸ hc)
        · exact ih _ _ _ _ _ _ _ h
    | cons c0 L' =>
      by_cases hlt : c0.v < pos
      · rw [step_cons_lt t _ N pos s lw c0 L' cs hlt] at h; exact ih _ _ _ _ _ _ _ h
      by_cases hlow : lowKill2 D s pos N (c0 :: L') lw = true
      · rw [step_cons_low t _ N pos s lw c0 L' cs hlt hlow] at h
        simp only [Option.some.injEq] at h
        intro c hc; exact h ▸ hc
      obtain ⟨cs1, h1, h2⟩ := step_cons t _ N pos s lw c0 L' cs hlt hlow r h
      intro c hc
      have hc1 := ih _ _ _ _ _ _ _ h2 c hc
      rcases inc_cases (dfs D t f) N s lw c0 L' cs cs1 h1 with ⟨_, _, rfl⟩ | ⟨_, h3⟩ | ⟨_, rfl⟩
      · exact hc1
      · exact ih _ _ _ _ _ _ _ h3 c hc1
      · exact hc1

theorem dfs_sound (t : Tr) (hd : dataOK D t = true) (hc : Ctx D P) :
    ∀ (fuel N pos : ℕ) (s : St) (L : List Cand) (lw : Aux) (cs r : List Cut) (X : Finset ℕ),
    dfs D t fuel N pos s L lw cs = some r → (∀ c ∈ cs, Good D c) → InvX D P N pos s X →
    Cover P X N pos L → L.Pairwise (fun a b => a.v ≤ b.v) → (∀ c ∈ L, Honest D X N c) →
    AuxOK2 D N lw → False := by
  have ht : Tr.ok t = true := (dataOK_parts hd).1
  intro fuel
  induction fuel with
  | zero => intro N pos s L lw cs r X h; exact absurd h (by simp [dfs])
  | succ f ih =>
    intro N pos s L lw cs r X h hcs hi hcov hsort hhon hlw
    rw [dfs_succ] at h
    cases L with
    | nil =>
      by_cases hlow : lowKill2 D s pos N [] lw = true
      · exact lowKill_false hd hc hi hcov hhon hsort hlw.1 (lowKill2_imp hlw hlow)
      have hi' := trans_inv hi hcov
      have hgc := gen_cover t ht hc hi'
      have hgs := gen_sorted D t (2 * N - 1) s
      have hgh := gen_honest D t X (2 * N - 1) s hi.opX (fun o ho => (hi.prime hc (hi.opX o ho)).1.pos)
      cases cs with
      | nil =>
        rw [step_nil_nil t _ N pos s lw hlow] at h
        exact ih _ _ _ _ _ _ _ X h hcs hi' hgc hgs hgh (auxOK2_next hlw (by have := hi.hN; omega))
      | cons c0 cs' =>
        rcases step_nil_cons t _ N pos s lw c0 cs' hlow r h with ⟨hN, hs, _⟩ | h
        · apply hcs c0 List.mem_cons_self P hc X
          rw [← hN, ← hs]
          exact hi'
        · exact ih _ _ _ _ _ _ _ X h hcs hi' hgc hgs hgh (auxOK2_next hlw (by have := hi.hN; omega))
    | cons c0 L' =>
      have hsort' := List.pairwise_cons.mp hsort
      have hhon' : ∀ c ∈ L', Honest D X N c := fun c hc => hhon c (List.mem_cons_of_mem _ hc)
      have hh := hhon c0 List.mem_cons_self
      by_cases hlt : c0.v < pos
      · rw [step_cons_lt t _ N pos s lw c0 L' cs hlt] at h
        refine ih _ _ _ _ _ _ _ X h hcs hi ?_ hsort'.2 hhon' hlw
        intro p hp hpX hpp hp2N
        obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX hpp hp2N
        rcases List.mem_cons.mp hc' with rfl | hc'
        · omega
        · exact ⟨c', hc', hc'v⟩
      by_cases hlow : lowKill2 D s pos N (c0 :: L') lw = true
      · exact lowKill_false hd hc hi hcov hhon hsort hlw.1 (lowKill2_imp hlw hlow)
      have hposv : pos ≤ c0.v := by omega
      have hvX : c0.v ∉ X := hi.notMem hposv hh.2.2.1
      obtain ⟨cs1, h1, h2⟩ := step_cons t _ N pos s lw c0 L' cs hlt hlow r h
      by_cases hvP : c0.v ∈ P
      · have hval := valid_of_mem hi hh hvP hvX
        obtain ⟨hi2, hcov2⟩ := ins_inv hc hi hh hvP hposv hval hcov hsort
        have hhon2 : ∀ c ∈ L', Honest D (insert c0.v X) N c :=
          fun c hc => honest_mono (Finset.subset_insert _ _) (hhon' c hc)
        rcases inc_cases (dfs D t f) N s lw c0 L' cs cs1 h1 with ⟨_, hu, _⟩ | ⟨_, h3⟩ | ⟨hv, _⟩
        · exact upKill_false hc hi2 hu
        · exact ih _ _ _ _ _ _ _ _ h3 hcs hi2 (cover_filter hi2 hcov2 hhon2)
            (hsort'.2.filter _) (fun c hc => hhon2 c (List.mem_of_mem_filter hc)) hlw
        · rw [hval] at hv; exact absurd hv (by simp)
      · have hcs1 : ∀ c ∈ cs1, Good D c := by
          intro c hc'
          rcases inc_cases (dfs D t f) N s lw c0 L' cs cs1 h1 with ⟨_, _, rfl⟩ | ⟨_, h3⟩ | ⟨_, rfl⟩
          · exact hcs c hc'
          · exact hcs c (dfs_sub t _ _ _ _ _ _ _ _ h3 c hc')
          · exact hcs c hc'
        obtain ⟨hi2, hcov2⟩ := skip_inv hi hh hposv hvP hcov hsort
        exact ih _ _ _ _ _ _ _ X h2 hcs1 hi2 hcov2 hsort'.2 hhon' hlw

theorem checkCut_dfs (t : Tr) (fuel : ℕ) (c : Cut) (cs : List Cut) (h : checkCut D t fuel c cs = true) :
    dfs D t fuel c.N c.N (stOf D c.xs) (gen D t c.N (stOf D c.xs)) (aux0 D c.N) cs = some [] := by
  unfold checkCut at h
  dsimp only at h
  split at h
  · assumption
  · simp at h

theorem checkCut_sound (t : Tr) (hd : dataOK D t = true) (fuel : ℕ) (c : Cut) (cs : List Cut)
    (h : checkCut D t fuel c cs = true) (hcs : ∀ c' ∈ cs, Good D c') : Good D c := by
  have ht : Tr.ok t = true := (dataOK_parts hd).1
  intro P hc X hi
  exact dfs_sound t hd hc fuel _ _ _ _ _ cs _ X (checkCut_dfs t fuel c cs h) hcs hi
    (gen_cover t ht hc hi) (gen_sorted _ _ _ _)
    (gen_honest D t X _ _ hi.opX (fun o ho => (hi.prime hc (hi.opX o ho)).1.pos)) (auxOK2_0 D _)

theorem ag_nil : ∀ c' ∈ ([] : List Cut), Good D c' := by simp

theorem ag_cons {c : Cut} {cs : List Cut} (h : Good D c) (hs : ∀ c' ∈ cs, Good D c') :
    ∀ c' ∈ c :: cs, Good D c' := by
  intro c' hc'
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact h
  · exact hs c' hc'

end search

/- Part H: the initial invariant, and the reduction from the hypotheses of H2 to `Ctx`. -/

theorem v3_dvd : ∀ (f m : ℕ), 3 ^ (v3 f m) ∣ m := by
  intro f
  induction f with
  | zero => intro m; simp [v3]
  | succ f ih =>
    intro m
    simp only [v3]
    split_ifs with h
    · have h3 : m = 3 * (m / 3) := by have := Nat.mod_add_div m 3; simp at h; omega
      rw [pow_succ, h3, Nat.mul_comm 3 (m / 3)]
      rw [Nat.mul_div_cancel _ (by norm_num : 0 < 3)]
      exact Nat.mul_dvd_mul_right (ih (m / 3)) 3
    · simp

theorem v3_list_dvd : ∀ (l : List ℕ), 3 ^ ((l.map (fun x => v3 64 (x + 1))).sum) ∣ (l.map (fun x => x + 1)).prod := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact Nat.mul_dvd_mul (v3_dvd 64 (x + 1)) ih

/-- The initial state is in the invariant. -/
theorem inv_root {D : Dat} {P : Finset ℕ} (hc : Ctx D P) : InvX D P 5 5 (stOf D []) D.inn.toFinset := by
  have hsub : D.inn.toFinset ⊆ P := fun x hx => hc.inn x (List.mem_toFinset.mp hx)
  refine ⟨hsub, fun x hx => List.mem_toFinset.mpr hx, ?_, ?_, ?_, ?_, ?_, ?_, hc.used0, ?_,
    le_refl _, le_refl _, by norm_num⟩
  · intro p hp hp5
    exact absurd (hc.ge5 hp) (by omega)
  · intro x hx; right; exact List.mem_toFinset.mp hx
  · simp only [stOf, List.reverse_nil, List.foldl_nil, st0]
    rw [List.prod_toFinset _ hc.innd]
  · simp only [stOf, List.reverse_nil, List.foldl_nil, st0]
    rw [List.prod_toFinset _ hc.innd, List.map_id']
  · intro c hcX p hp hpX hdv
    simp only [stOf, List.reverse_nil, List.foldl_nil, st0]
    exact hc.op0 c (List.mem_toFinset.mp hcX) p hp (fun h => hpX (List.mem_toFinset.mpr h)) hdv
  · intro o ho
    simp only [stOf, List.reverse_nil, List.foldl_nil, st0] at ho
    exact List.mem_toFinset.mpr (hc.op0X o ho)
  · simp only [stOf, List.reverse_nil, List.foldl_nil, st0]
    intro hdiv
    apply hc.ledger
    have hu := hc.used0
    have h1 := v3_list_dvd D.inn
    rw [← List.prod_toFinset _ hc.innd] at h1
    rw [prod_split hsub (fun p => p + 1)]
    have : D.E + 1 = (D.inn.map (fun x => v3 64 (x + 1))).sum +
        (D.E - (D.inn.map (fun x => v3 64 (x + 1))).sum + 1) := by omega
    rw [this, pow_add]
    exact Nat.mul_dvd_mul h1 hdiv


/- Glue for the 3^13 leaf: from the hypotheses of H2 to `Ctx`. -/

/-- the computable side conditions on the piece data -/
def initOK (D : Dat) : Bool :=
  D.E == 13 && D.wmn == 29410068351828833461075968 && D.wmd == 14705043399286453586110954 &&
    D.upn == 1594323 && D.upd == 797162 &&
  decide D.inn.Nodup && D.inn.all (fun x => x != 2 && x != 3) &&
    D.op0.all (fun o => D.inn.contains o) &&
    decide ((D.inn.map (fun x => v3 64 (x + 1))).sum ≤ D.E) &&
    D.inn.all (fun c => D.op0.contains c || c == 257 || c == 398581 ||
      D.inn.any (fun y => y != c && (y + 1) % c == 0))

theorem two57 {m : ℕ} (h8 : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨u, hu⟩ : ∃ u, m = 8 * (2 * u + 1) := ⟨m / 16, by omega⟩
  rw [hu, pow_mul]
  have := (show Odd (2 * u + 1) from ⟨u, rfl⟩).nat_add_dvd_pow_add_pow (2 ^ 8) 1
  simpa using this

/-- The reduction: the hypotheses of H2 (with the premises of the piece, as `D.inn` / `D.out`)
give the context of the search. -/
theorem ctx_of_H2 (D : Dat) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13)
    (h8 : padicValNat 2 n % 16 = 8) (h262 : 262 ≤ padicValNat 2 n)
    (hDin : ∀ x ∈ D.inn, x ∣ n) (hDp : ∀ x ∈ D.inn, x.Prime) (hDout : ∀ x ∈ D.out, ¬ x ∣ n)
    (hchk : initOK D = true) : ∃ P, Ctx D P := by
  have hn0 : n ≠ 0 := h.2.ne'
  simp only [initOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hE, hwn⟩, hwd⟩, hun⟩, hud⟩, hnd⟩, h23⟩, hop⟩, hu0⟩, hcl⟩ := hchk
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h three (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  set m := padicValNat 2 n with hmdef
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) with hPdef
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hdv
    have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hdv)
    simp [this]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, _, S6, S7, S8⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK balance
  have hne3 : ∀ p ∈ P, p ≠ 3 := by
    intro p hp h3
    have := (Finset.mem_filter.mp hp).2
    exact this (by simp [h3])
  have memP : ∀ x, x.Prime → x ≠ 2 → x ≠ 3 → x ∣ n → x ∈ P := by
    intro x hx hx2 hx3 hxn
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx2, Nat.mem_primeFactors.mpr ⟨hx, hxn, hn0⟩⟩, ?_⟩
    simpa using hx3
  have hinP : ∀ x ∈ D.inn, x ∈ P := fun x hx =>
    memP x (hDp x hx) (h23 x hx).1 (h23 x hx).2 (hDin x hx)
  have hm262 : 262 ≤ m := h262
  have h257 : 257 ∣ 2 ^ m + 1 := two57 h8
  refine ⟨P, ⟨fun p hp => (hP p hp).1, fun p hp => (hP p hp).2, hne3,
    fun p hp c hc hc2 hc3 hdv => S1 c hc hc2 (hnz hc3) p hp hdv,
    fun c hc hc2 hc3 p hp p' hp' h1 h2 => S3 c hc hc2 (hnz hc3) p hp p' hp' h1 h2,
    fun c hc hc2 hc3 p hp => S6 c hc hc2 (hnz hc3) p hp,
    hinP, hnd, ?_, ?_, hop, hu0, ?_, ?_, ?_⟩⟩
  all_goals try rw [hE]
  all_goals try rw [hwn, hwd]
  all_goals try rw [hun, hud]
  · -- OUT
    intro x hx hxP
    exact hDout x hx (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hxP).1).2)
  · -- the members whose parent is identified are not open
    intro c hcin p hp hpin hdv
    have hcp := hDp c hcin
    rcases hcl c hcin with ((h1 | h1) | h1) | ⟨y, hy, hyc, hyd⟩
    · exact h1
    · subst h1
      exact absurd hdv (S4 257 hcp (by norm_num) (hnz (by norm_num)) h257 p hp)
    · subst h1
      exact absurd hdv (S8 398581 hcp (by norm_num) (hnz (by norm_num)) (by norm_num) p hp)
    · exfalso
      have hyd' : c ∣ y + 1 := Nat.dvd_of_mod_eq_zero hyd
      have := S3 c hcp (h23 c hcin).1 (hnz (h23 c hcin).2) p hp y (hinP y hy) hdv hyd'
      exact hpin (this ▸ hy)
  · -- the 3-ledger
    intro hdiv
    have h1 : 3 ^ 14 ∣ 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p := by
      rw [← balance]; exact Dvd.dvd.mul_left hdiv _
    have h2 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := by
      have e : 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p = 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
      rw [e, show (3 : ℕ) ^ 14 = 3 ^ 13 * 3 by norm_num] at h1
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h2 with h3 | h3
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h3)
      omega
    · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3
      exact hne3 p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p).symm
  · -- lower weight
    set A := ∏ p ∈ P, p
    set A1 := ∏ p ∈ P, (p + 1)
    set Q := 2 ^ m with hQ
    have hA : 0 < A := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
    have hbal : (Q + 1) * 1594324 * A1 = 2 * Q * 1594323 * A := by
      have hb := balance
      have e : 2 ^ (m + 1) = 2 * Q := by rw [hQ, pow_succ, Nat.mul_comm]
      rw [e] at hb
      norm_num at hb
      linarith
    have h64 : 2 ^ 64 ≤ Q := hQ ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [e64] at h64
    have core : 29410068351828833461075968 * (Q + 1) * 1594324 ≤
        14705043399286453586110954 * (2 * Q) * 1594323 := by
      linarith
    have key : (29410068351828833461075968 * A) * ((Q + 1) * 1594324) ≤
        (14705043399286453586110954 * A1) * ((Q + 1) * 1594324) := by
      have e1 : (14705043399286453586110954 * A1) * ((Q + 1) * 1594324) =
          14705043399286453586110954 * (2 * Q * 1594323 * A) := by
        rw [← hbal]; ring
      rw [e1]
      calc (29410068351828833461075968 * A) * ((Q + 1) * 1594324) =
            (29410068351828833461075968 * (Q + 1) * 1594324) * A := by ring
        _ ≤ (14705043399286453586110954 * (2 * Q) * 1594323) * A := Nat.mul_le_mul_right _ core
        _ = 14705043399286453586110954 * (2 * Q * 1594323 * A) := by ring
    exact Nat.le_of_mul_le_mul_right key (by positivity)
  · -- upper weight
    set A := ∏ p ∈ P, p
    set A1 := ∏ p ∈ P, (p + 1)
    set Q := 2 ^ m with hQ
    have hA : 0 < A := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
    have hbal : (Q + 1) * 1594324 * A1 = 2 * Q * 1594323 * A := by
      have hb := balance
      have e : 2 ^ (m + 1) = 2 * Q := by rw [hQ, pow_succ, Nat.mul_comm]
      rw [e] at hb
      norm_num at hb
      linarith
    have key : (797162 * A1) * ((Q + 1) * 1594324) < (1594323 * A) * ((Q + 1) * 1594324) := by
      have e1 : (797162 * A1) * ((Q + 1) * 1594324) = 797162 * (2 * Q * 1594323 * A) := by
        rw [← hbal]; ring
      rw [e1]
      have : 797162 * (2 * Q) < (Q + 1) * 1594324 := by omega
      calc 797162 * (2 * Q * 1594323 * A) = (797162 * (2 * Q)) * (1594323 * A) := by ring
        _ < ((Q + 1) * 1594324) * (1594323 * A) := Nat.mul_lt_mul_of_pos_right this (by positivity)
        _ = (1594323 * A) * ((Q + 1) * 1594324) := by ring
    exact Nat.lt_of_mul_lt_mul_right key

def DD : Dat := ⟨[5, 7, 11, 13, 17, 19, 23, 43, 53, 103, 257, 617, 398581], [31, 47], [23, 53],
  [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951, 618970019642690137449562111, 162259276829213363391578010288127, 170141183460469231731687303715884105727],
  [5, 11, 17, 23, 47, 53, 71, 107, 191, 383, 431, 647, 863, 971, 1151, 2591, 4373, 6143, 6911, 8747, 13121, 15551, 23327, 27647, 62207, 73727, 139967, 165887, 294911, 314927, 442367, 472391, 497663, 786431, 995327, 1062881, 2519423, 10616831, 17915903, 18874367, 25509167, 30233087, 63700991, 95551487, 169869311, 204073343, 214990847, 4076863487, 4353564671, 6115295231, 6530347007, 7247757311, 9172942847, 10319560703, 10871635967, 32614907903, 51539607551, 82556485631, 185752092671, 417942208511, 495338913791, 824633720831, 1174136684543, 2348273369087, 3710851743743, 7421703487487, 16698832846847, 18786186952703, 26388279066623, 56358560858111, 66795331387391, 79164837199871, 84537841287167, 150289495621631, 213986410758143, 285315214344191, 507227047723007, 1141260857376767, 3423782572130303, 4274901208793087, 18260173718028287, 27390260577042431, 57711166318706687, 108086391056891903, 438244169232678911, 1168651117953810431, 1385067991648960511, 2462343096264818687, 14023813415445725183, 17509995351216488447],
  13, 29410068351828833461075968, 14705043399286453586110954, 1594323, 797162⟩

set_option maxRecDepth 100000 in
open Tr in
def T : Tr := (n (n (n (n (n (n (n (n (n (n e 15 3 e) 35 5 (n e 45 3 e)) 63 3 (n (n e 91 7 e) 95 5 e)) 105 3 (n (n (n e 143 11 e) 161 7 e) 183 3 (n (n e 215 5 e) 253 11 e))) 255 3 (n (n (n (n e 273 3 e) 275 5 (n e 287 7 e)) 323 17 (n (n e 381 3 e) 413 7 e)) 423 3 (n (n (n e 485 5 e) 507 3 e) 511 7 (n (n e 551 19 e) 575 5 e)))) 633 3 (n (n (n (n (n e 635 5 e) 735 3 (n e 763 7 e)) 765 3 (n (n e 767 13 e) 841 29 e)) 843 3 (n (n (n e 847 7 e) 861 3 e) 1015 5 (n (n e 1023 3 e) 1095 3 e))) 1145 5 (n (n (n (n e 1241 17 e) 1265 5 (n e 1267 7 e)) 1271 31 (n (n e 1295 5 e) 1457 31 e)) 1465 5 (n (n (n e 1467 3 e) 1527 3 e) 1535 5 (n (n e 1643 31 e) 1653 3 e))))) 1655 5 (n (n (n (n (n (n e 1683 3 e) 1687 7 (n e 1695 3 e)) 1725 3 (n (n e 1727 11 e) 1905 3 e)) 1943 29 (n (n (n e 2031 3 e) 2047 23 e) 2191 7 (n (n e 2201 31 e) 2205 3 e))) 2285 5 (n (n (n (n e 2291 29 e) 2301 3 (n e 2303 7 e)) 2465 5 (n (n e 2483 13 e) 2525 5 e)) 2535 3 (n (n (n e 2915 5 e) 2931 3 e) 2935 5 (n (n e 2941 17 e) 2943 3 e)))) 3047 11 (n (n (n (n (n e 3055 5 e) 3063 3 (n e 3071 37 e)) 3287 19 (n (n e 3311 7 e) 3367 7 e)) 3375 3 (n (n (n e 3437 7 e) 3445 5 e) 3447 3 (n (n e 3451 7 e) 3455 5 e))) 3801 3 (n (n (n (n e 3811 37 e) 3813 3 (n e 3815 5 e)) 3887 13 (n (n e 4063 17 e) 4095 3 e)) 18036973 4241 (n (n (n e 18723857 4201 e) 28090367 4271 e) 28311497 4801 (n (n e 29835977 5197 e) 31246751 4691 e)))))) 31252943 4639 (n (n (n (n (n (n (n e 36175483 5507 e) 39615871 4877 (n e 39768181 5333 e)) 48234127 6451 (n (n e 50323423 4099 e) 50331647 6563 e)) 53833027 4283 (n (n (n e 54257663 6323 e) 62175083 6659 e) 62282201 4723 (n (n e 62493251 4519 e) 71784991 5471 e))) 75087871 5701 (n (n (n (n e 75205631 4421 e) 75482111 4289 (n e 79322293 4663 e)) 81391663 6089 (n (n e 82686143 8291 e) 82955071 5821 e)) 83337167 6577 (n (n (n e 90699263 9239 e) 100126783 8807 e) 100650463 4451 (n (n e 100650911 5821 e) 100651007 6761 e)))) 107665321 5839 (n (n (n (n (n e 107667551 8893 e) 107679191 5381 (n e 111099367 4159 e)) 111134851 4909 (n (n e 111135487 5101 e) 112359943 9857 e)) 113123323 8581 (n (n (n e 118841773 4583 e) 119797247 9769 e) 124380727 7937 (n (n e 144295807 11171 e) 144326647 9403 e))) 144637951 7817 (n (n (n (n e 144703211 11897 e) 149790863 5189 (n e 149813263 11437 e)) 149814527 10799 (n (n e 150208511 4817 e) 150417023 7681 e)) 150500351 11149 (n (n (n e 150831103 5477 e) 150966911 8641 e) 165372287 9749 (n (n e 165421051 4919 e) 165781123 6133 e))))) 187501631 7247 (n (n (n (n (n (n e 200667127 12823 e) 215359211 7307 (n e 217052831 9463 e)) 220463863 6263 (n (n e 220724863 8317 e) 222257311 11423 e)) 238623751 5009 (n (n (n e 248090411 9281 e) 248091197 6871 e) 248266687 4567 (n (n e 249973631 15401 e) 250011133 5987 e))) 250011263 14723 (n (n (n (n e 288454273 6547 e) 289347727 8039 (n e 299581727 5107 e)) 299614207 4789 (n (n e 300834613 13789 e) 301000703 12637 e)) 301203443 17047 (n (n (n e 301931647 13291 e) 301940543 11987 e) 316951867 5807 (n (n e 318046207 10499 e) 331612543 11719 e)))) 333336511 8923 (n (n (n (n (n e 333392887 14149 e) 359338751 9491 (n e 399434303 17597 e)) 399442177 6329 (n (n e 401339401 7019 e) 430715903 4649 e)) 430716751 17293 (n (n (n e 430718423 6983 e) 432636103 12713 e) 433990663 11897 (n (n e 434021591 11213 e) 434110447 4931 e))) 444514591 4723 (n (n (n (n e 444514687 5231 e) 444592831 4273 (n e 449439791 19937 e)) 451731647 17387 (n (n e 452983511 17387 e) 475427801 4517 e)) 475516351 8807 (n (n (n e 479171327 10891 e) 497529023 7159 e) 500004671 4877 (n (n e 500004761 8747 e) 500133133 21247 e))))))) 500133247 12919 (n (n (n (n (n (n (n (n e 536803327 5197 e) 574291747 8737 (n e 576450257 15581 e)) 577306591 7121 (n (n e 578219071 4789 e) 578742743 4691 e)) 578793463 15541 (n (n (n e 578797567 19973 e) 578813887 6983 e) 599187013 17729 (n (n e 599256611 7129 e) 599258111 8681 e))) 599259151 17491 (n (n (n (n e 599260351 15121 e) 602001391 8273 (n e 603902591 5563 e)) 603975023 17839 (n (n e 603978007 16333 e) 603978943 17497 e)) 603979007 23087 (n (n (n e 634067311 17911 e) 638820031 7669 e) 645971021 5531 (n (n e 646085003 4219 e) 651156851 5923 e)))) 651157951 15031 (n (n (n (n (n e 661684223 6221 e) 664937023 7561 (n e 666632191 6491 e)) 666757807 10369 (n (n e 713296543 4817 e) 769560823 11003 e)) 771227551 21841 (n (n (n e 805175263 5059 e) 805206911 7681 e) 805306367 15683 (n (n e 861339503 4549 e) 861436847 6551 e))) 861585743 16547 (n (n (n (n e 864344671 6151 e) 864506063 14159 (n e 868122623 14347 e)) 868190143 17681 (n (n e 868210687 10009 e) 868217983 11717 e)) 868218397 17231 (n (n (n e 884997613 10867 e) 888923521 5839 e) 898745453 27541 (n (n e 898847071 9043 e) 951004441 8209 e))))) 954126847 10889 (n (n (n (n (n (n e 958377691 9337 e) 958377967 6763 (n e 992451913 5501 e)) 1000266271 17597 (n (n e 1073733631 8941 e) 1148583871 10631 e)) 1152436111 24697 (n (n (n e 1153836031 4517 e) 1154294263 7237 e) 1154480707 12037 (n (n e 1156653181 14717 e) 1157390911 29059 e))) 1157586943 8707 (n (n (n (n e 1157615551 13729 e) 1198327271 16061 (n e 1201664657 16927 e)) 1201666567 20789 (n (n e 1204026973 22441 e) 1207726591 4787 e)) 1207727071 6113 (n (n (n e 1323270911 5827 e) 1323360253 10453 e) 1323368413 10037 (n (n e 1327327571 34511 e) 1327494683 7517 e)))) 1328632831 10259 (n (n (n (n (n e 1329726847 10273 e) 1333778177 4597 (n e 1333785703 9151 e)) 1451188223 12101 (n (n e 1597826623 20521 e) 1729012127 9629 e)) 1729082491 22307 (n (n (n e 1730743103 36973 e) 1731135421 32029 e) 1736219767 31643 (n (n e 1736439647 6011 e) 1777860583 15391 e))) 1797746207 6997 (n (n (n (n e 1797746303 10639 e) 1811936911 18121 (n e 1811939231 6679 e)) 1908256991 5783 (n (n e 1909505503 8171 e) 1984394297 6043 e)) 1984564831 6491 (n (n (n e 1999784063 34213 e) 2000089087 13669 e) 2147090431 7247 (n (n e 2297086591 14951 e) 2305276747 25939 e)))))) 2307657727 8329 (n (n (n (n (n (n (n e 2314878883 15887 e) 2314969871 6571 (n e 2315255743 4391 e)) 2397039401 36017 (n (n e 2403336191 17359 e) 2409603067 19141 e)) 2415454207 4679 (n (n (n e 2415524863 7741 e) 2415525863 46703 e) 2415900023 32143 (n (n e 2555673151 13513 e) 2584260127 4591 e))) 2604634847 7027 (n (n (n (n e 2645512213 4139 e) 2645547413 8563 (n e 2646736831 7951 e)) 2648072191 7537 (n (n e 2657265451 6689 e) 2666790911 17471 e)) 2667087547 27689 (n (n (n e 2902376447 7369 e) 3084887053 4327 e) 3084910207 7247 (n (n e 3208896511 44699 e) 3210347743 36131 e)))) 3212432407 5167 (n (n (n (n (n e 3439853567 5737 e) 3445745711 26711 (n e 3463827391 7507 e)) 3472846813 23059 (n (n e 3472859111 12289 e) 3472877567 9221 e)) 3556332223 22643 (n (n (n e 3595433983 28393 e) 3623868047 41957 e) 3623873983 52727 (n (n e 3817980031 4567 e) 3818067991 4483 e))) 3822964687 44851 (n (n (n (n e 3833606143 10711 e) 3833659657 30269 (n e 3968268323 44651 e)) 3979352063 10651 (n (n e 4001070263 13007 e) 4294436863 21407 e)) 4294443007 33601 (n (n (n e 4294967293 9241 e) 4593571711 47623 e) 4594334207 45821 (n (n e 4611628451 15667 e) 4615437823 62743 e))))) 4625752447 21569 (n (n (n (n (n (n e 4627365311 4591 e) 4629563647 31517 (n e 4630460413 8839 e)) 4630461943 16979 (n (n e 4630475903 31091 e) 4630476271 9137 e)) 4630503421 5531 (n (n (n e 4793015827 4931 e) 4794064511 32089 e) 4813160447 32479 (n (n e 4813344761 5483 e) 4814534653 4229 e))) 4819206143 4253 (n (n (n (n e 5091640831 8819 e) 5209107457 11437 (n e 5292503003 46523 e)) 5332757503 54013 (n (n e 5332758527 66403 e) 5332770031 7129 e)) 5334760351 50227 (n (n (n e 5335113983 6899 e) 5335147903 28753 e) 6173967871 61129 (n (n e 6173968291 66089 e) 6391078657 12211 e)))) 6420695551 26981 (n (n (n (n (n e 6425673343 5179 e) 6441664511 30431 (n e 6442400057 13789 e)) 6891359231 82471 (n (n e 6891491423 55603 e) 6891495487 50159 e)) 6892686271 31541 (n (n (n e 6909518183 11087 e) 6944430847 55399 e) 6944477887 7703 (n (n e 6944563211 14489 e) 6944636921 37889 e))) 7190984831 4663 (n (n (n (n e 7247747711 55927 e) 7647879907 28433 (n e 7665893237 84223 e)) 7958410741 53503 (n (n e 7971796607 24413 e) 7999156111 4409 e)) 8000569327 71089 (n (n (n e 8001429311 78901 e) 8002131967 23143 e) 8002207231 4951 (n (n e 9187902847 4133 e) 9188411383 46489 e)))))))) 9188573567 6983 (n (n (n (n (n (n (n (n (n e 9188573791 19531 e) 9188667967 44809 (n e 9236905471 21193 e)) 9626320883 32887 (n (n e 9626707711 72019 e) 9661698047 80849 e)) 9661710301 67801 (n (n (n e 10183281607 47779 e) 10418539007 28627 e) 10583436287 5623 (n (n e 10585950223 11579 e) 10619894171 73459 e))) 10619961343 5743 (n (n (n (n e 10666767871 48623 e) 10668355063 6983 (n e 10668572671 26777 e)) 12782157823 35731 (n (n e 12835094527 22147 e) 12835594333 69427 e)) 12835618687 74713 (n (n (n e 12851216383 97973 e) 12880658761 5003 e) 12882280447 8039 (n (n e 12883263487 55163 e) 12884803367 6203 e)))) 12884865023 84067 (n (n (n (n (n e 13782909683 96931 e) 13782960403 7883 (n e 13818694111 10267 e)) 13844464663 57847 (n (n e 14158160767 72949 e) 14158187767 8761 e)) 14220722143 65983 (n (n (n e 14224469887 60689 e) 14479767571 19219 e) 14492724863 13267 (n (n e 14495496143 29021 e) 14495514623 7247 e))) 15216583231 37277 (n (n (n (n e 15276048383 15073 e) 15295759823 4259 (n e 15875138143 11971 e)) 15879230623 13421 (n (n e 16000139263 71119 e) 18375993343 5077 e)) 18377146751 44273 (n (n (n e 18377147647 65837 e) 18377341951 6637 e) 18446548927 8779 (n (n e 18461260291 17669 e) 18509461247 7877 e))))) 18518607871 24767 (n (n (n (n (n (n e 18519031807 26161 e) 18522044413 6271 (n e 19174016207 26021 e)) 19176333311 5449 (n (n e 19223559427 23669 e) 19249486621 5147 e)) 19323682687 8713 (n (n (n e 19324206911 18593 e) 19324895101 5923 e) 20358910807 4817 (n (n e 20639121407 43753 e) 20674081391 54167 e))) 20674288343 39727 (n (n (n (n e 21222428671 4657 e) 21330828163 87253 (n e 21331027903 34543 e)) 21331034047 76829 (n (n e 21331116031 6907 e) 21339041791 20353 e)) 22879774783 68597 (n (n (n e 24461180927 5569 e) 24592255543 28439 e) 24679237663 53173 (n (n e 24695611393 7949 e) 25563275263 6091 e)))) 25568444287 89899 (n (n (n (n (n e 25671135103 73613 e) 25671172063 5059 (n e 25680690271 6997 e)) 25682782207 13381 (n (n e 25685393407 104891 e) 25702694911 29959 e)) 25762447873 20399 (n (n (n e 25765085183 39983 e) 25766559487 7019 e) 25769601023 4241 (n (n e 25769754613 10667 e) 27565819363 70139 e))) 27759658763 89153 (n (n (n (n e 27777746851 160789 e) 27779137471 6763 (n e 27779874431 8243 e)) 27782684407 15473 (n (n e 27782807287 30509 e) 28223536897 26099 e)) 28319717791 11933 (n (n (n e 28441378807 14563 e) 28441440253 74587 e) 28441574911 35983 (n (n e 30427379327 16067 e) 30552096661 117319 e)))))) 30666957631 74449 (n (n (n (n (n (n (n e 31996541887 8293 e) 32005716991 6229 (n e 34087092607 182803 e)) 34091033671 74887 (n (n e 34353184807 89519 e) 34359670783 33773 e)) 36751015423 66643 (n (n (n e 36754295167 81647 e) 36754423807 19237 e) 36754425823 94777 (n (n e 36754672127 23173 e) 36754673407 17077 e))) 36884639023 17609 (n (n (n (n e 36888559247 5279 e) 38351921143 50077 (n e 38352715727 170111 e)) 38506831871 12289 (n (n e 38528089087 70489 e) 38554017727 79801 e)) 38646841087 18911 (n (n (n e 38654703103 18947 e) 40717821607 44159 e) 40736129023 9341 (n (n e 40884482047 6659 e) 42347789311 187711 e)))) 42368962891 143287 (n (n (n (n (n e 42472972291 12517 e) 42479386111 32089 (n e 42479910887 114311 e)) 42668654207 140417 (n (n e 42670751743 176383 e) 42671145343 83233 e)) 42677241883 9601 (n (n (n e 49005727711 40759 e) 49190703487 58549 e) 49257765247 4889 (n (n e 49383078463 109819 e) 51126485503 22787 e))) 51130709887 34757 (n (n (n (n e 51354666367 193789 e) 51371431207 22721 (n e 51533266937 5051 e)) 51533266943 93893 (n (n e 51539202047 73061 e) 51539213567 119653 e)) 55127604703 9007 (n (n (n e 55556898811 4421 e) 55565549023 14737 e) 55565614591 105397 (n (n e 56632886143 4817 e) 56883150847 10181 e))))) 56891539423 138629 (n (n (n (n (n (n e 56897867743 99349 e) 56897871871 7691 (n e 56908316671 11953 e)) 57528778687 63607 (n (n e 57774414751 35491 e) 63658069003 66191 e)) 64011433487 11593 (n (n (n e 64017654751 5527 e) 68719345663 20897 e) 73509346783 11171 (n (n e 73768838347 180043 e) 73786195711 24781 e))) 74079035903 20333 (n (n (n (n e 74087619503 39409 e) 76689825283 118051 (n e 77293674463 242161 e)) 77296827631 7933 (n (n e 77308820207 15287 e) 77309308927 132347 e)) 81466253311 278867 (n (n (n e 83348054003 5507 e) 84672108277 54973 e) 84738572287 22111 (n (n e 84945993721 60901 e) 84949126607 5413 e)))) 84959821823 28793 (n (n (n (n (n e 85310445631 287257 e) 85324136423 21377 (n e 85324320511 204521 e)) 85361800423 37571 (n (n e 92024517631 44483 e) 98011455391 13309 e)) 98770575493 39503 (n (n (n e 102258937093 5413 e) 102542148607 149867 e) 102684949501 81049 (n (n e 102810779647 77617 e) 103066042367 207497 e))) 110262885791 205487 (n (n (n (n e 111130738687 126013 e) 112889987071 288053 (n e 113765515231 253447 e)) 113778667591 17387 (n (n e 113793917983 6101 e) 115548864511 185723 e)) 115627659481 44263 (n (n (n e 127986497791 12703 e) 127986695167 22973 e) 136340238367 210437 (n (n e 136340240383 34883 e) 137421651967 28627 e))))))) 137421914143 7817 (n (n (n (n (n (n (n (n e 147017702407 242201 e) 148051607551 66553 (n e 154587348991 128971 e)) 154587364831 15583 (n (n e 154587365311 4723 e) 154618355707 5147 e)) 154618380281 32057 (n (n (n e 154618625533 83269 e) 162728936641 91079 e) 162729020221 121631 (n (n e 169919542271 19471 e) 170648272351 6449 e))) 170668285951 18503 (n (n (n (n e 170724949951 5521 e) 204514395103 4721 (n e 204547817471 7559 e)) 205361496061 16189 (n (n e 205369900927 121421 e) 205462257661 205063 e)) 206123303167 31469 (n (n (n e 206124867583 223211 e) 206133264383 13103 e) 206156801023 8329 (n (n e 221099105791 23027 e) 227531030527 256049 e)))) 227555978833 24709 (n (n (n (n (n e 244252432387 384437 e) 256045735423 175949 (n e 294034362301 41957 e)) 296265595033 50599 (n (n e 308042268671 6803 e) 309187117027 184441 e)) 325865009023 346013 (n (n (n e 333392296703 35201 e) 339783974911 30241 e) 341297856511 5581 (n (n e 341336522623 46919 e) 341349233663 10837 e))) 341394317311 36467 (n (n (n (n e 393523370263 113089 e) 394819789183 41143 (n e 410719891261 190031 e)) 410723022847 236507 (n (n e 412266528511 17093 e) 412313190403 47293 e)) 412313603711 5011 (n (n (n e 412316073853 4903 e) 440982868063 640259 e) 444524331007 63667 (n (n e 453118787581 6917 e) 455057378143 400903 e))))) 455183040511 5261 (n (n (n (n (n (n e 486838069247 38189 e) 507945103433 214133 (n e 509675962343 4567 e)) 511937874991 53233 (n (n e 549655150591 18719 e) 549751611391 18583 e)) 588073934593 10781 (n (n (n e 592615794703 43649 e) 618396250111 383527 e) 618470561663 36037 (n (n e 618475290623 786431 e) 682597797887 454159 e))) 682765549567 15973 (n (n (n (n e 783956393221 8627 e) 790267887613 91771 (n e 818023768063 319279 e)) 821932555231 221623 (n (n e 821949366247 24517 e) 824492991523 344621 e)) 824493212671 4813 (n (n (n e 824499494911 292661 e) 824632090621 8039 e) 884396423167 30517 (n (n e 888955981567 321721 e) 906071638111 4733 e)))) 910124122111 609673 (n (n (n (n (n e 910359135481 10433 e) 910366080991 354971 (n e 990677827583 995327 e)) 1023996018193 47147 (n (n e 1024045613047 742591 e) 1099301619253 577007 e)) 1176149548543 19051 (n (n (n e 1180310700031 568577 e) 1232169074687 173917 e) 1236749254591 187763 (n (n e 1236941123321 4673 e) 1236950581247 206911 e))) 1320903770111 4549 (n (n (n (n e 1365179947007 11491 e) 1365186183071 130439 (n e 1642591228093 91639 e)) 1642955026177 21101 (n (n e 1648994812417 4481 e) 1649264197631 32839 e)) 1806306361471 109073 (n (n (n e 1812475117567 37021 e) 1812475150327 324073 e) 1812475150333 4157 (n (n e 2047751499967 823219 e) 2181837143047 988591 e)))))) 2198725462111 6337 (n (n (n (n (n (n (n e 2199006478303 26627 e) 2199023255551 13367 (n e 2352103129087 24571 e)) 2370796519423 1187947 (n (n e 2709040551743 7417 e) 2730542599711 1044893 e)) 2783138807807 44519 (n (n (n e 2972033482751 1186657 e) 3147634479487 267727 e) 3148202019397 22367 (n (n e 3148205023231 5879 e) 3158948446207 33721 e))) 3160691900383 36469 (n (n (n (n e 3161095928383 62299 e) 3272232370177 21757 (n e 3285918414847 330427 e)) 3287797464031 146833 (n (n e 3298509662191 15541 e) 3298534883323 74887 e)) 3298534883327 144899 (n (n (n e 3555796847663 20129 e) 3555823976447 11579 e) 3612479586301 1176277 (n (n e 3640917145927 63781 e) 3641058475903 25999 e)))) 4363652305951 145177 (n (n (n (n (n e 4363653415423 514639 e) 4398012891133 4421 (n e 4908348506107 362927 e)) 5207326066687 8123 (n (n e 6317101039681 1419247 e) 6545530150903 46757 e)) 6595727589343 129229 (n (n (n e 6595996024831 1457891 e) 6597019435007 4217 e) 7111634388503 1304167 (n (n e 7281791105671 11839 e) 7282112822143 85517 e))) 7849874675711 9601 (n (n (n (n e 8191005999871 13159 e) 8727373541407 24023 (n e 8796023816191 20333 e)) 11888133931007 40993 (n (n e 12591234842623 7757 e) 13191723218941 118411 e)) 13194038673407 1539691 (n (n (n e 13194113449471 219941 e) 13194139527103 13649 e) 14561985953791 677539 (n (n e 14565857165311 16223 e) 17590021781503 6947 e))))) 18966575570303 45613 (n (n (n (n (n (n e 21134460321791 9733 e) 21170259345407 2343661 (n e 25091190554623 265891 e)) 25288574124031 151817 (n (n e 26388226898911 383683 e) 26748301344767 11807 e)) 28999391019007 94399 (n (n (n e 29454273871871 538513 e) 35180077105153 13691 e) 35184095264767 31013 (n (n e 37772381984767 12713 e) 37907378208253 48991 e))) 50371232310367 598571 (n (n (n (n e 50536808317453 967739 e) 52767966101503 225263 (n e 52776558108671 2715617 e)) 70359885807487 7129 (n (n e 100192997081087 684751 e) 115998476730361 683041 e)) 116495887106047 7607 (n (n (n e 140719503179263 3623821 e) 281472292360183 12899 e) 562948342546423 316321 (n (n e 676302730297343 31723 e) 3711949040779261 83071 e)))) 4057816381784063 63700991 (n (n (n (n (n e 9007199254740991 6361 e) 11399736556781567 8623 (n e 12173449145352191 20775899 e)) 20266198323167231 96337 (n (n e 28855583159353343 169869311 e) 30399297484750847 16043893 e)) 54780521154084863 4733 (n (n (n e 76948221758275583 3751273 e) 86566749478060031 442367 e) 486388759756013567 786431 (n (n e 576460752303423487 179951 e) 615585774066204671 107857 e))) 4674604471815241727 22920721 (n (n (n (n e 6232805962420322303 743731 e) 8310407949893763071 14713 e) 12465611924840644607 42073 (n (n e 14774058577588912127 506281417 e) 16620815899787526143 4076863487 e)) 147573952589676412927 193707721 (n (n (n e 2361183241434822606847 228479 e) 158456325028528675187087900671 11447 e) 2535301200456458802993406410751 7432339208719 (n (n e 10141204801825835211973625643007 2550183799 e) 649037107316853453566312041152511 745988807 e)))))))))

def dOK : dataOK DD T = true := by decide +kernel

def iOK : initOK DD = true := by decide +kernel

def k0 : Cut := ⟨5, []⟩
def k10 : Cut := ⟨4097, [2207, 127]⟩
def k1180 : Cut := ⟨4097, [3391, 127]⟩
def k1181 : Cut := ⟨8193, [6143, 3391, 127]⟩
def k1185 : Cut := ⟨131073, [94207, 6143, 3391, 127]⟩
def k2355 : Cut := ⟨262145, [131071, 6143, 3391, 127]⟩
def k2356 : Cut := ⟨524289, [524287, 282577, 131071, 6143, 3391, 127]⟩
def k3117 : Cut := ⟨524289, [524287, 131071, 6143, 3391, 127]⟩
def k3118 : Cut := ⟨1048577, [651071, 565247, 524287, 131071, 6143, 3391, 127]⟩
def k3383 : Cut := ⟨1048577, [1048573, 565247, 524287, 131071, 6143, 3391, 127]⟩
def k3545 : Cut := ⟨33554433, [33554167, 4194271, 1736191, 1048573, 565247, 524287, 131071, 6143, 3391, 127]⟩
def k4194 : Cut := ⟨1048577, [565247, 524287, 131071, 6143, 3391, 127]⟩
def k4420 : Cut := ⟨1048577, [1048573, 651071, 524287, 131071, 6143, 3391, 127]⟩
def k4852 : Cut := ⟨1048577, [1048573, 780287, 524287, 131071, 6143, 3391, 127]⟩
def k5278 : Cut := ⟨1048577, [1048573, 786431, 524287, 131071, 6143, 3391, 127]⟩
def k5438 : Cut := ⟨2097153, [1572607, 1048573, 786431, 524287, 131071, 6143, 3391, 127]⟩
def k6283 : Cut := ⟨1048577, [786431, 524287, 131071, 6143, 3391, 127]⟩
def k6609 : Cut := ⟨1048577, [1048573, 524287, 131071, 6143, 3391, 127]⟩
def k6693 : Cut := ⟨1048577, [524287, 131071, 6143, 3391, 127]⟩
def k6891 : Cut := ⟨131073, [6143, 3391, 127]⟩
def k7738 : Cut := ⟨131073, [48767, 6781, 3391, 127]⟩
def k8230 : Cut := ⟨65537, [6781, 3391, 127]⟩
def k8411 : Cut := ⟨131073, [131071, 73727, 6781, 3391, 127]⟩
def k8653 : Cut := ⟨262145, [216991, 131071, 73727, 6781, 3391, 127]⟩
def k8655 : Cut := ⟨1048577, [433981, 216991, 131071, 73727, 6781, 3391, 127]⟩
def k10099 : Cut := ⟨4194305, [4194271, 524287, 216991, 131071, 73727, 6781, 3391, 127]⟩
def k10806 : Cut := ⟨131073, [131071, 81371, 6781, 3391, 127]⟩
def k11181 : Cut := ⟨131073, [131071, 94207, 6781, 3391, 127]⟩
def k11504 : Cut := ⟨262145, [195071, 131071, 94207, 6781, 3391, 127]⟩
def k11860 : Cut := ⟨262145, [216991, 131071, 94207, 6781, 3391, 127]⟩
def k11861 : Cut := ⟨524289, [524287, 294911, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k12449 : Cut := ⟨524289, [524287, 433981, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k12450 : Cut := ⟨1048577, [780287, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k12873 : Cut := ⟨1048577, [786431, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k12963 : Cut := ⟨16777217, [16777183, 786431, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k14011 : Cut := ⟨4194305, [3471847, 1048573, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k14015 : Cut := ⟨67108865, [67108351, 9043871, 3471847, 1048573, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k15341 : Cut := ⟨4194305, [4194271, 1048573, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k15688 : Cut := ⟨8388609, [6782903, 4194271, 1048573, 524287, 433981, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k17208 : Cut := ⟨524289, [524287, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k17508 : Cut := ⟨1048577, [1048573, 786431, 780287, 524287, 216991, 131071, 94207, 6781, 3391, 127]⟩
def k18133 : Cut := ⟨131073, [94207, 6781, 3391, 127]⟩
def k18386 : Cut := ⟨131073, [131071, 105983, 6781, 3391, 127]⟩
def k19082 : Cut := ⟨131073, [131071, 6781, 3391, 127]⟩
def k19465 : Cut := ⟨262145, [216991, 141311, 131071, 6781, 3391, 127]⟩
def k20057 : Cut := ⟨8193, [8191, 3391, 127]⟩
def k20059 : Cut := ⟨32769, [27127, 8191, 3391, 127]⟩
def k20061 : Cut := ⟨131073, [73727, 27127, 8191, 3391, 127]⟩
def k20725 : Cut := ⟨262145, [262111, 94207, 27127, 8191, 3391, 127]⟩
def k21498 : Cut := ⟨524289, [524287, 94207, 27127, 8191, 3391, 127]⟩
def k21820 : Cut := ⟨1048577, [1048447, 786431, 780287, 524287, 94207, 27127, 8191, 3391, 127]⟩
def k22107 : Cut := ⟨1048577, [1048573, 1048447, 786431, 524287, 94207, 27127, 8191, 3391, 127]⟩
def k22739 : Cut := ⟨131073, [131071, 27127, 8191, 3391, 127]⟩
def k22740 : Cut := ⟨262145, [140207, 131071, 27127, 8191, 3391, 127]⟩
def k23286 : Cut := ⟨262145, [141311, 131071, 27127, 8191, 3391, 127]⟩
def k23290 : Cut := ⟨4194305, [3145721, 524287, 141311, 131071, 27127, 8191, 3391, 127]⟩
def k23679 : Cut := ⟨16777217, [16777183, 4194271, 524287, 141311, 131071, 27127, 8191, 3391, 127]⟩
def k24538 : Cut := ⟨524289, [141311, 131071, 27127, 8191, 3391, 127]⟩
def k25530 : Cut := ⟨524289, [524287, 195071, 131071, 27127, 8191, 3391, 127]⟩
def k26077 : Cut := ⟨1048577, [1048573, 1048447, 524287, 195071, 131071, 27127, 8191, 3391, 127]⟩
def k26728 : Cut := ⟨1048577, [1048447, 524287, 195071, 131071, 27127, 8191, 3391, 127]⟩
def k27390 : Cut := ⟨524289, [524287, 196583, 131071, 27127, 8191, 3391, 127]⟩
def k27391 : Cut := ⟨1048577, [565247, 524287, 196583, 131071, 27127, 8191, 3391, 127]⟩
def k28012 : Cut := ⟨1048577, [786431, 524287, 196583, 131071, 27127, 8191, 3391, 127]⟩
def k28678 : Cut := ⟨1048577, [1048573, 524287, 196583, 131071, 27127, 8191, 3391, 127]⟩
def k28991 : Cut := ⟨262145, [262111, 131071, 27127, 8191, 3391, 127]⟩
def k29090 : Cut := ⟨524289, [524287, 294911, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k29392 : Cut := ⟨524289, [524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k29393 : Cut := ⟨1048577, [780287, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k29566 : Cut := ⟨4194305, [4194271, 780287, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k30071 : Cut := ⟨1048577, [786431, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k30384 : Cut := ⟨4194305, [2991103, 786431, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k30881 : Cut := ⟨4194305, [4194271, 786431, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k31119 : Cut := ⟨16777217, [16777183, 4194271, 786431, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k31439 : Cut := ⟨4194305, [786431, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k32416 : Cut := ⟨1048577, [1048573, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k32931 : Cut := ⟨4194305, [4194271, 2991103, 1048573, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k33359 : Cut := ⟨4194305, [2991103, 1048573, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k33633 : Cut := ⟨4194305, [4194271, 1048573, 524287, 524221, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k34275 : Cut := ⟨524289, [524287, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k34359 : Cut := ⟨1048577, [786431, 565247, 524287, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k34590 : Cut := ⟨1048577, [1048573, 786431, 780287, 524287, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k34915 : Cut := ⟨1048577, [1048573, 786431, 524287, 262111, 131071, 27127, 8191, 3391, 127]⟩
def k35185 : Cut := ⟨262145, [131071, 27127, 8191, 3391, 127]⟩
def k35500 : Cut := ⟨524289, [524287, 131071, 27127, 8191, 3391, 127]⟩
def k35881 : Cut := ⟨131073, [27127, 8191, 3391, 127]⟩
def k35964 : Cut := ⟨262145, [262111, 140207, 27127, 8191, 3391, 127]⟩
def k36512 : Cut := ⟨262145, [262111, 141311, 27127, 8191, 3391, 127]⟩
def k37054 : Cut := ⟨262145, [262111, 27127, 8191, 3391, 127]⟩
def k37209 : Cut := ⟨262145, [27127, 8191, 3391, 127]⟩
def k37521 : Cut := ⟨32769, [27647, 8191, 3391, 127]⟩
def k38628 : Cut := ⟨65537, [35327, 8191, 3391, 127]⟩
def k39021 : Cut := ⟨131073, [131071, 35327, 8191, 3391, 127]⟩
def k39232 : Cut := ⟨262145, [195071, 141307, 131071, 35327, 8191, 3391, 127]⟩
def k39745 : Cut := ⟨262145, [262111, 141307, 131071, 35327, 8191, 3391, 127]⟩
def k40355 : Cut := ⟨262145, [141307, 131071, 35327, 8191, 3391, 127]⟩
def k40825 : Cut := ⟨65537, [48767, 8191, 3391, 127]⟩
def k41036 : Cut := ⟨131073, [131071, 94207, 48767, 8191, 3391, 127]⟩
def k41529 : Cut := ⟨65537, [8191, 3391, 127]⟩
def k41704 : Cut := ⟨8193, [3391, 127]⟩
def k42191 : Cut := ⟨4097, [127]⟩
def k42450 : Cut := ⟨8193, [6143, 5087, 127]⟩
def k42487 : Cut := ⟨131073, [131071, 94207, 24571, 20347, 6143, 5087, 127]⟩
def k43442 : Cut := ⟨32769, [20347, 6143, 5087, 127]⟩
def k43946 : Cut := ⟨8193, [8191, 5087, 127]⟩
def k43947 : Cut := ⟨16385, [8831, 8191, 5087, 127]⟩
def k43952 : Cut := ⟨524289, [524287, 131071, 35323, 8831, 8191, 5087, 127]⟩
def k45054 : Cut := ⟨16385, [16381, 8191, 5087, 127]⟩
def k45502 : Cut := ⟨65537, [40693, 20347, 16381, 8191, 5087, 127]⟩
def k46005 : Cut := ⟨131073, [131071, 40693, 20347, 16381, 8191, 5087, 127]⟩
def k46455 : Cut := ⟨262145, [131071, 40693, 20347, 16381, 8191, 5087, 127]⟩
def k47053 : Cut := ⟨65537, [48767, 20347, 16381, 8191, 5087, 127]⟩
def k48051 : Cut := ⟨8193, [8191, 6143, 127]⟩
def k48083 : Cut := ⟨131073, [131071, 16381, 8831, 8191, 6143, 127]⟩
def k48264 : Cut := ⟨524289, [524287, 131071, 16381, 8831, 8191, 6143, 127]⟩
def k48265 : Cut := ⟨1048577, [565183, 524287, 131071, 16381, 8831, 8191, 6143, 127]⟩
def k48706 : Cut := ⟨4194305, [4194271, 565183, 524287, 131071, 16381, 8831, 8191, 6143, 127]⟩
def k49102 : Cut := ⟨33554433, [33554167, 33548287, 4194271, 565183, 524287, 131071, 16381, 8831, 8191, 6143, 127]⟩
def k49414 : Cut := ⟨33554433, [33554167, 4194271, 565183, 524287, 131071, 16381, 8831, 8191, 6143, 127]⟩
def k50243 : Cut := ⟨1048577, [1048573, 524287, 131071, 16381, 8831, 8191, 6143, 127]⟩
def k51439 : Cut := ⟨16385, [8831, 8191, 6143, 127]⟩
def k51441 : Cut := ⟨65537, [35323, 24571, 8831, 8191, 6143, 127]⟩
def k51937 : Cut := ⟨65537, [48767, 24571, 8831, 8191, 6143, 127]⟩
def k52802 : Cut := ⟨32769, [8831, 8191, 6143, 127]⟩
def k53439 : Cut := ⟨16385, [16381, 13567, 8191, 6143, 127]⟩
def k53440 : Cut := ⟨32769, [24571, 16381, 13567, 8191, 6143, 127]⟩
def k53834 : Cut := ⟨2097153, [524287, 131071, 24571, 16381, 13567, 8191, 6143, 127]⟩
def k54123 : Cut := ⟨4194305, [4194271, 2991103, 524287, 131071, 24571, 16381, 13567, 8191, 6143, 127]⟩
def k54247 : Cut := ⟨8388609, [5209727, 4194271, 2991103, 524287, 131071, 24571, 16381, 13567, 8191, 6143, 127]⟩
def k55175 : Cut := ⟨4194305, [4194271, 3145721, 524287, 131071, 24571, 16381, 13567, 8191, 6143, 127]⟩
def k55557 : Cut := ⟨4194305, [4194271, 524287, 131071, 24571, 16381, 13567, 8191, 6143, 127]⟩
def k55912 : Cut := ⟨524289, [131071, 24571, 16381, 13567, 8191, 6143, 127]⟩
def k56235 : Cut := ⟨1048577, [786431, 786271, 131071, 24571, 16381, 13567, 8191, 6143, 127]⟩
def k56369 : Cut := ⟨33554433, [33554167, 4194271, 786431, 786271, 131071, 24571, 16381, 13567, 8191, 6143, 127]⟩
def k57059 : Cut := ⟨1048577, [976823, 786271, 131071, 24571, 16381, 13567, 8191, 6143, 127]⟩
def k57543 : Cut := ⟨131073, [24571, 16381, 13567, 8191, 6143, 127]⟩
def k58107 : Cut := ⟨262145, [24571, 16381, 13567, 8191, 6143, 127]⟩
def k58458 : Cut := ⟨65537, [35327, 16381, 13567, 8191, 6143, 127]⟩
def k59127 : Cut := ⟨65537, [36857, 16381, 13567, 8191, 6143, 127]⟩
def k59582 : Cut := ⟨524289, [524287, 131071, 94207, 36857, 16381, 13567, 8191, 6143, 127]⟩
def k59771 : Cut := ⟨4194305, [4194271, 1179421, 1048573, 589711, 524287, 131071, 94207, 36857, 16381, 13567, 8191, 6143, 127]⟩
def k61118 : Cut := ⟨16385, [13567, 8191, 6143, 127]⟩
def k61428 : Cut := ⟨32769, [24571, 13567, 8191, 6143, 127]⟩
def k61999 : Cut := ⟨16385, [16381, 14627, 8191, 6143, 127]⟩
def k62444 : Cut := ⟨16385, [16381, 15263, 8191, 6143, 127]⟩
def k63313 : Cut := ⟨129, []⟩
def k63557 : Cut := ⟨4097, [367, 191]⟩
def k63558 : Cut := ⟨8193, [8191, 4583, 367, 191]⟩
def k64657 : Cut := ⟨8193, [8191, 6143, 367, 191]⟩
def k64990 : Cut := ⟨524289, [524287, 131071, 13567, 8191, 6143, 367, 191]⟩
def k65241 : Cut := ⟨1048577, [1048573, 1048447, 524287, 131071, 13567, 8191, 6143, 367, 191]⟩
def k65520 : Cut := ⟨2097153, [2096893, 1048573, 1048447, 524287, 131071, 13567, 8191, 6143, 367, 191]⟩
def k66581 : Cut := ⟨16385, [8191, 6143, 367, 191]⟩
def k67229 : Cut := ⟨8193, [8191, 367, 191]⟩
def k67639 : Cut := ⟨16385, [16381, 13567, 11743, 8191, 367, 191]⟩
def k68058 : Cut := ⟨513, [383, 191]⟩
def k68240 : Cut := ⟨4097, [3391, 383, 191]⟩
def k68509 : Cut := ⟨65537, [36671, 6781, 3391, 383, 191]⟩
def k69302 : Cut := ⟨8193, [8191, 3391, 383, 191]⟩
def k70024 : Cut := ⟨65537, [27127, 8191, 3391, 383, 191]⟩
def k70025 : Cut := ⟨131073, [131071, 98047, 94207, 27127, 8191, 3391, 383, 191]⟩
def k71010 : Cut := ⟨32769, [8191, 3391, 383, 191]⟩
def k72622 : Cut := ⟨513, [383, 211]⟩
def k72647 : Cut := ⟨2049, [1471, 383, 211]⟩
def k72758 : Cut := ⟨131073, [98047, 8191, 6143, 1471, 383, 211]⟩
def k72855 : Cut := ⟨1048577, [1048447, 524287, 98047, 8191, 6143, 1471, 383, 211]⟩
def k73929 : Cut := ⟨131073, [131071, 8191, 6143, 1471, 383, 211]⟩
def k74238 : Cut := ⟨2097153, [1728511, 196583, 131071, 8191, 6143, 1471, 383, 211]⟩
def k74809 : Cut := ⟨262145, [262111, 131071, 8191, 6143, 1471, 383, 211]⟩
def k75225 : Cut := ⟨524289, [524287, 262111, 131071, 8191, 6143, 1471, 383, 211]⟩
def k75672 : Cut := ⟨4194305, [4194271, 524287, 262111, 131071, 8191, 6143, 1471, 383, 211]⟩
def k75877 : Cut := ⟨16777217, [16777183, 12050431, 4194271, 524287, 262111, 131071, 8191, 6143, 1471, 383, 211]⟩
def k76360 : Cut := ⟨16777217, [12050431, 4194271, 524287, 262111, 131071, 8191, 6143, 1471, 383, 211]⟩
def k77154 : Cut := ⟨524289, [262111, 131071, 8191, 6143, 1471, 383, 211]⟩
def k77592 : Cut := ⟨1048577, [786431, 262111, 131071, 8191, 6143, 1471, 383, 211]⟩
def k78195 : Cut := ⟨524289, [524287, 323251, 131071, 8191, 6143, 1471, 383, 211]⟩
def k78892 : Cut := ⟨524289, [524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k78893 : Cut := ⟨1048577, [1048573, 1048447, 648191, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k79602 : Cut := ⟨1048577, [1048447, 648191, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k79778 : Cut := ⟨2097153, [2096893, 1568767, 1048447, 648191, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k80757 : Cut := ⟨1048577, [1048573, 1048447, 786431, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k81221 : Cut := ⟨2097153, [1728511, 1048573, 1048447, 786431, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k81627 : Cut := ⟨1048577, [1048447, 786431, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k81887 : Cut := ⟨2097153, [2096893, 1728511, 1568767, 1048447, 786431, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k82282 : Cut := ⟨2097153, [2096893, 1728511, 1572607, 1048447, 786431, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k82763 : Cut := ⟨1048577, [1048573, 1048447, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k82764 : Cut := ⟨2097153, [2096893, 1728511, 1572607, 1568767, 1048573, 1048447, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k83064 : Cut := ⟨2097153, [1728511, 1572607, 1568767, 1048573, 1048447, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k83421 : Cut := ⟨2097153, [2096893, 1728511, 1568767, 1048573, 1048447, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k83978 : Cut := ⟨1048577, [1048447, 524287, 131071, 8191, 6143, 1471, 383, 211]⟩
def k84634 : Cut := ⟨2049, [1531, 383, 211]⟩
def k84652 : Cut := ⟨8193, [8191, 6143, 1531, 383, 211]⟩
def k84655 : Cut := ⟨65537, [35327, 8191, 6143, 1531, 383, 211]⟩
def k84799 : Cut := ⟨262145, [131071, 35327, 8191, 6143, 1531, 383, 211]⟩
def k86005 : Cut := ⟨524289, [524287, 131071, 36857, 8191, 6143, 1531, 383, 211]⟩
def k86049 : Cut := ⟨1048577, [1048447, 589711, 524287, 131071, 36857, 8191, 6143, 1531, 383, 211]⟩
def k87132 : Cut := ⟨131073, [36857, 8191, 6143, 1531, 383, 211]⟩
def k87553 : Cut := ⟨65537, [48991, 8191, 6143, 1531, 383, 211]⟩
def k87554 : Cut := ⟨131073, [77647, 48991, 8191, 6143, 1531, 383, 211]⟩
def k88155 : Cut := ⟨1048577, [1048447, 131071, 94207, 48991, 8191, 6143, 1531, 383, 211]⟩
def k88725 : Cut := ⟨2097153, [2096893, 1048447, 131071, 94207, 48991, 8191, 6143, 1531, 383, 211]⟩
def k89192 : Cut := ⟨131073, [94207, 48991, 8191, 6143, 1531, 383, 211]⟩
def k89239 : Cut := ⟨262145, [262111, 94207, 48991, 8191, 6143, 1531, 383, 211]⟩
def k90100 : Cut := ⟨131073, [131071, 48991, 8191, 6143, 1531, 383, 211]⟩
def k90698 : Cut := ⟨262145, [262111, 131071, 48991, 8191, 6143, 1531, 383, 211]⟩
def k91113 : Cut := ⟨524289, [524287, 524221, 310591, 262111, 131071, 48991, 8191, 6143, 1531, 383, 211]⟩
def k91496 : Cut := ⟨524289, [524287, 524221, 262111, 131071, 48991, 8191, 6143, 1531, 383, 211]⟩
def k91747 : Cut := ⟨262145, [131071, 48991, 8191, 6143, 1531, 383, 211]⟩
def k92054 : Cut := ⟨65537, [8191, 6143, 1531, 383, 211]⟩
def k92134 : Cut := ⟨131073, [131071, 94207, 81023, 8191, 6143, 1531, 383, 211]⟩
def k93004 : Cut := ⟨16385, [16381, 8831, 8191, 1531, 383, 211]⟩
def k94484 : Cut := ⟨513, [421, 211]⟩
def k94616 : Cut := ⟨8193, [8191, 6143, 1103, 421, 211]⟩
def k95428 : Cut := ⟨8193, [8191, 4603, 1151, 421, 211]⟩
def k96393 : Cut := ⟨8193, [8191, 6143, 1151, 421, 211]⟩
def k96715 : Cut := ⟨131073, [131071, 24571, 8191, 6143, 1151, 421, 211]⟩
def k97007 : Cut := ⟨262145, [262111, 131071, 24571, 8191, 6143, 1151, 421, 211]⟩
def k97841 : Cut := ⟨2049, [1471, 421, 211]⟩
def k97847 : Cut := ⟨131073, [131071, 24571, 8191, 6143, 5051, 1471, 421, 211]⟩
def k99190 : Cut := ⟨257, []⟩
def k99731 : Cut := ⟨2049, [1531, 733, 383, 367]⟩
def k99990 : Cut := ⟨4097, [3391, 3061, 1531, 733, 383, 367]⟩
def k100084 : Cut := ⟨8193, [8191, 6121, 3391, 3061, 1531, 733, 383, 367]⟩
def k100769 : Cut := ⟨8193, [8191, 6143, 3391, 3061, 1531, 733, 383, 367]⟩
def k101183 : Cut := ⟨8193, [8191, 6781, 3391, 3061, 1531, 733, 383, 367]⟩
def k101302 : Cut := ⟨262145, [216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 383, 367]⟩
def k101557 : Cut := ⟨524289, [524287, 433981, 216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 383, 367]⟩
def k101560 : Cut := ⟨4194305, [2350847, 524287, 433981, 216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 383, 367]⟩
def k101944 : Cut := ⟨4194305, [3471847, 524287, 433981, 216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 383, 367]⟩
def k103074 : Cut := ⟨524289, [524287, 216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 383, 367]⟩
def k103150 : Cut := ⟨1048577, [562943, 524287, 216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 383, 367]⟩
def k103367 : Cut := ⟨4194305, [4194271, 2251771, 562943, 524287, 216991, 131071, 16381, 8191, 6781, 3391, 3061, 1531, 733, 383, 367]⟩
def k104781 : Cut := ⟨4097, [3061, 1531, 733, 383, 367]⟩
def k105070 : Cut := ⟨8193, [8191, 6121, 4397, 3061, 1531, 733, 383, 367]⟩
def k105519 : Cut := ⟨8193, [8191, 6143, 4397, 3061, 1531, 733, 383, 367]⟩
def k105886 : Cut := ⟨8193, [8191, 6121, 5087, 3061, 1531, 733, 383, 367]⟩
def k106481 : Cut := ⟨32769, [20347, 12241, 8191, 6121, 5087, 3061, 1531, 733, 383, 367]⟩
def k106968 : Cut := ⟨131073, [131071, 97927, 20347, 12241, 8191, 6121, 5087, 3061, 1531, 733, 383, 367]⟩
def k107870 : Cut := ⟨8193, [8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k107885 : Cut := ⟨131073, [131071, 36857, 13567, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k108939 : Cut := ⟨65537, [13567, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k109512 : Cut := ⟨16385, [16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k109515 : Cut := ⟨131073, [131071, 24481, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k109638 : Cut := ⟨1048577, [1048573, 524287, 131071, 24481, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k109976 : Cut := ⟨33554433, [33548287, 25161727, 1048573, 524287, 131071, 24481, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k110733 : Cut := ⟨33554433, [33548287, 1048573, 524287, 131071, 24481, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k111353 : Cut := ⟨4194305, [3472771, 1572607, 524287, 131071, 24481, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k111833 : Cut := ⟨4194305, [4194271, 1572607, 524287, 131071, 24481, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k112453 : Cut := ⟨2097153, [524287, 131071, 24481, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k112889 : Cut := ⟨4194305, [4194271, 3472771, 524287, 131071, 24481, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k113274 : Cut := ⟨524289, [131071, 24481, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k114709 : Cut := ⟨524289, [524287, 131071, 24571, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k115145 : Cut := ⟨2097153, [1566847, 524287, 131071, 24571, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k115967 : Cut := ⟨524289, [131071, 24571, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k116493 : Cut := ⟨131073, [24571, 16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k117108 : Cut := ⟨32769, [16381, 12241, 8191, 6143, 6121, 3061, 1531, 733, 383, 367]⟩
def k118243 : Cut := ⟨8193, [8191, 6781, 6143, 4397, 3391, 1531, 733, 383, 367]⟩
def k118327 : Cut := ⟨262145, [216991, 131071, 8191, 6781, 6143, 4397, 3391, 1531, 733, 383, 367]⟩
def k119988 : Cut := ⟨8193, [8191, 6781, 6121, 4603, 3391, 3061, 1531, 1151, 383, 367]⟩

def c119988 : checkCut DD T 10000000 k119988 [] = true := by decide +kernel
theorem g119988 : Good DD k119988 :=
  checkCut_sound T dOK 10000000 k119988 [] c119988 ag_nil
def c118327 : checkCut DD T 10000000 k118327 [] = true := by decide +kernel
theorem g118327 : Good DD k118327 :=
  checkCut_sound T dOK 10000000 k118327 [] c118327 ag_nil
def c118243 : checkCut DD T 10000000 k118243 [k118327] = true := by decide +kernel
theorem g118243 : Good DD k118243 :=
  checkCut_sound T dOK 10000000 k118243 [k118327] c118243 (ag_cons g118327 ag_nil)
def c117108 : checkCut DD T 10000000 k117108 [] = true := by decide +kernel
theorem g117108 : Good DD k117108 :=
  checkCut_sound T dOK 10000000 k117108 [] c117108 ag_nil
def c116493 : checkCut DD T 10000000 k116493 [] = true := by decide +kernel
theorem g116493 : Good DD k116493 :=
  checkCut_sound T dOK 10000000 k116493 [] c116493 ag_nil
def c115967 : checkCut DD T 10000000 k115967 [] = true := by decide +kernel
theorem g115967 : Good DD k115967 :=
  checkCut_sound T dOK 10000000 k115967 [] c115967 ag_nil
def c115145 : checkCut DD T 10000000 k115145 [] = true := by decide +kernel
theorem g115145 : Good DD k115145 :=
  checkCut_sound T dOK 10000000 k115145 [] c115145 ag_nil
def c114709 : checkCut DD T 10000000 k114709 [k115145] = true := by decide +kernel
theorem g114709 : Good DD k114709 :=
  checkCut_sound T dOK 10000000 k114709 [k115145] c114709 (ag_cons g115145 ag_nil)
def c113274 : checkCut DD T 10000000 k113274 [] = true := by decide +kernel
theorem g113274 : Good DD k113274 :=
  checkCut_sound T dOK 10000000 k113274 [] c113274 ag_nil
def c112889 : checkCut DD T 10000000 k112889 [] = true := by decide +kernel
theorem g112889 : Good DD k112889 :=
  checkCut_sound T dOK 10000000 k112889 [] c112889 ag_nil
def c112453 : checkCut DD T 10000000 k112453 [k112889] = true := by decide +kernel
theorem g112453 : Good DD k112453 :=
  checkCut_sound T dOK 10000000 k112453 [k112889] c112453 (ag_cons g112889 ag_nil)
def c111833 : checkCut DD T 10000000 k111833 [] = true := by decide +kernel
theorem g111833 : Good DD k111833 :=
  checkCut_sound T dOK 10000000 k111833 [] c111833 ag_nil
def c111353 : checkCut DD T 10000000 k111353 [] = true := by decide +kernel
theorem g111353 : Good DD k111353 :=
  checkCut_sound T dOK 10000000 k111353 [] c111353 ag_nil
def c110733 : checkCut DD T 10000000 k110733 [] = true := by decide +kernel
theorem g110733 : Good DD k110733 :=
  checkCut_sound T dOK 10000000 k110733 [] c110733 ag_nil
def c109976 : checkCut DD T 10000000 k109976 [] = true := by decide +kernel
theorem g109976 : Good DD k109976 :=
  checkCut_sound T dOK 10000000 k109976 [] c109976 ag_nil
def c109638 : checkCut DD T 10000000 k109638 [k109976, k110733] = true := by decide +kernel
theorem g109638 : Good DD k109638 :=
  checkCut_sound T dOK 10000000 k109638 [k109976, k110733] c109638 (ag_cons g109976 (ag_cons g110733 ag_nil))
def c109515 : checkCut DD T 10000000 k109515 [k109638, k111353, k111833, k112453, k113274] = true := by decide +kernel
theorem g109515 : Good DD k109515 :=
  checkCut_sound T dOK 10000000 k109515 [k109638, k111353, k111833, k112453, k113274] c109515 (ag_cons g109638 (ag_cons g111353 (ag_cons g111833 (ag_cons g112453 (ag_cons g113274 ag_nil)))))
def c109512 : checkCut DD T 10000000 k109512 [k109515, k114709, k115967, k116493, k117108] = true := by decide +kernel
theorem g109512 : Good DD k109512 :=
  checkCut_sound T dOK 10000000 k109512 [k109515, k114709, k115967, k116493, k117108] c109512 (ag_cons g109515 (ag_cons g114709 (ag_cons g115967 (ag_cons g116493 (ag_cons g117108 ag_nil)))))
def c108939 : checkCut DD T 10000000 k108939 [] = true := by decide +kernel
theorem g108939 : Good DD k108939 :=
  checkCut_sound T dOK 10000000 k108939 [] c108939 ag_nil
def c107885 : checkCut DD T 10000000 k107885 [] = true := by decide +kernel
theorem g107885 : Good DD k107885 :=
  checkCut_sound T dOK 10000000 k107885 [] c107885 ag_nil
def c107870 : checkCut DD T 10000000 k107870 [k107885, k108939, k109512] = true := by decide +kernel
theorem g107870 : Good DD k107870 :=
  checkCut_sound T dOK 10000000 k107870 [k107885, k108939, k109512] c107870 (ag_cons g107885 (ag_cons g108939 (ag_cons g109512 ag_nil)))
def c106968 : checkCut DD T 10000000 k106968 [] = true := by decide +kernel
theorem g106968 : Good DD k106968 :=
  checkCut_sound T dOK 10000000 k106968 [] c106968 ag_nil
def c106481 : checkCut DD T 10000000 k106481 [k106968] = true := by decide +kernel
theorem g106481 : Good DD k106481 :=
  checkCut_sound T dOK 10000000 k106481 [k106968] c106481 (ag_cons g106968 ag_nil)
def c105886 : checkCut DD T 10000000 k105886 [k106481] = true := by decide +kernel
theorem g105886 : Good DD k105886 :=
  checkCut_sound T dOK 10000000 k105886 [k106481] c105886 (ag_cons g106481 ag_nil)
def c105519 : checkCut DD T 10000000 k105519 [] = true := by decide +kernel
theorem g105519 : Good DD k105519 :=
  checkCut_sound T dOK 10000000 k105519 [] c105519 ag_nil
def c105070 : checkCut DD T 10000000 k105070 [] = true := by decide +kernel
theorem g105070 : Good DD k105070 :=
  checkCut_sound T dOK 10000000 k105070 [] c105070 ag_nil
def c104781 : checkCut DD T 10000000 k104781 [k105070, k105519, k105886, k107870] = true := by decide +kernel
theorem g104781 : Good DD k104781 :=
  checkCut_sound T dOK 10000000 k104781 [k105070, k105519, k105886, k107870] c104781 (ag_cons g105070 (ag_cons g105519 (ag_cons g105886 (ag_cons g107870 ag_nil))))
def c103367 : checkCut DD T 10000000 k103367 [] = true := by decide +kernel
theorem g103367 : Good DD k103367 :=
  checkCut_sound T dOK 10000000 k103367 [] c103367 ag_nil
def c103150 : checkCut DD T 10000000 k103150 [k103367] = true := by decide +kernel
theorem g103150 : Good DD k103150 :=
  checkCut_sound T dOK 10000000 k103150 [k103367] c103150 (ag_cons g103367 ag_nil)
def c103074 : checkCut DD T 10000000 k103074 [k103150] = true := by decide +kernel
theorem g103074 : Good DD k103074 :=
  checkCut_sound T dOK 10000000 k103074 [k103150] c103074 (ag_cons g103150 ag_nil)
def c101944 : checkCut DD T 10000000 k101944 [] = true := by decide +kernel
theorem g101944 : Good DD k101944 :=
  checkCut_sound T dOK 10000000 k101944 [] c101944 ag_nil
def c101560 : checkCut DD T 10000000 k101560 [] = true := by decide +kernel
theorem g101560 : Good DD k101560 :=
  checkCut_sound T dOK 10000000 k101560 [] c101560 ag_nil
def c101557 : checkCut DD T 10000000 k101557 [k101560, k101944] = true := by decide +kernel
theorem g101557 : Good DD k101557 :=
  checkCut_sound T dOK 10000000 k101557 [k101560, k101944] c101557 (ag_cons g101560 (ag_cons g101944 ag_nil))
def c101302 : checkCut DD T 10000000 k101302 [k101557, k103074] = true := by decide +kernel
theorem g101302 : Good DD k101302 :=
  checkCut_sound T dOK 10000000 k101302 [k101557, k103074] c101302 (ag_cons g101557 (ag_cons g103074 ag_nil))
def c101183 : checkCut DD T 10000000 k101183 [k101302] = true := by decide +kernel
theorem g101183 : Good DD k101183 :=
  checkCut_sound T dOK 10000000 k101183 [k101302] c101183 (ag_cons g101302 ag_nil)
def c100769 : checkCut DD T 10000000 k100769 [] = true := by decide +kernel
theorem g100769 : Good DD k100769 :=
  checkCut_sound T dOK 10000000 k100769 [] c100769 ag_nil
def c100084 : checkCut DD T 10000000 k100084 [] = true := by decide +kernel
theorem g100084 : Good DD k100084 :=
  checkCut_sound T dOK 10000000 k100084 [] c100084 ag_nil
def c99990 : checkCut DD T 10000000 k99990 [k100084, k100769, k101183] = true := by decide +kernel
theorem g99990 : Good DD k99990 :=
  checkCut_sound T dOK 10000000 k99990 [k100084, k100769, k101183] c99990 (ag_cons g100084 (ag_cons g100769 (ag_cons g101183 ag_nil)))
def c99731 : checkCut DD T 10000000 k99731 [k99990, k104781, k118243] = true := by decide +kernel
theorem g99731 : Good DD k99731 :=
  checkCut_sound T dOK 10000000 k99731 [k99990, k104781, k118243] c99731 (ag_cons g99990 (ag_cons g104781 (ag_cons g118243 ag_nil)))
def c99190 : checkCut DD T 10000000 k99190 [k99731, k119988] = true := by decide +kernel
theorem g99190 : Good DD k99190 :=
  checkCut_sound T dOK 10000000 k99190 [k99731, k119988] c99190 (ag_cons g99731 (ag_cons g119988 ag_nil))
def c97847 : checkCut DD T 10000000 k97847 [] = true := by decide +kernel
theorem g97847 : Good DD k97847 :=
  checkCut_sound T dOK 10000000 k97847 [] c97847 ag_nil
def c97841 : checkCut DD T 10000000 k97841 [k97847] = true := by decide +kernel
theorem g97841 : Good DD k97841 :=
  checkCut_sound T dOK 10000000 k97841 [k97847] c97841 (ag_cons g97847 ag_nil)
def c97007 : checkCut DD T 10000000 k97007 [] = true := by decide +kernel
theorem g97007 : Good DD k97007 :=
  checkCut_sound T dOK 10000000 k97007 [] c97007 ag_nil
def c96715 : checkCut DD T 10000000 k96715 [k97007] = true := by decide +kernel
theorem g96715 : Good DD k96715 :=
  checkCut_sound T dOK 10000000 k96715 [k97007] c96715 (ag_cons g97007 ag_nil)
def c96393 : checkCut DD T 10000000 k96393 [k96715] = true := by decide +kernel
theorem g96393 : Good DD k96393 :=
  checkCut_sound T dOK 10000000 k96393 [k96715] c96393 (ag_cons g96715 ag_nil)
def c95428 : checkCut DD T 10000000 k95428 [] = true := by decide +kernel
theorem g95428 : Good DD k95428 :=
  checkCut_sound T dOK 10000000 k95428 [] c95428 ag_nil
def c94616 : checkCut DD T 10000000 k94616 [] = true := by decide +kernel
theorem g94616 : Good DD k94616 :=
  checkCut_sound T dOK 10000000 k94616 [] c94616 ag_nil
def c94484 : checkCut DD T 10000000 k94484 [k94616, k95428, k96393, k97841] = true := by decide +kernel
theorem g94484 : Good DD k94484 :=
  checkCut_sound T dOK 10000000 k94484 [k94616, k95428, k96393, k97841] c94484 (ag_cons g94616 (ag_cons g95428 (ag_cons g96393 (ag_cons g97841 ag_nil))))
def c93004 : checkCut DD T 10000000 k93004 [] = true := by decide +kernel
theorem g93004 : Good DD k93004 :=
  checkCut_sound T dOK 10000000 k93004 [] c93004 ag_nil
def c92134 : checkCut DD T 10000000 k92134 [] = true := by decide +kernel
theorem g92134 : Good DD k92134 :=
  checkCut_sound T dOK 10000000 k92134 [] c92134 ag_nil
def c92054 : checkCut DD T 10000000 k92054 [k92134] = true := by decide +kernel
theorem g92054 : Good DD k92054 :=
  checkCut_sound T dOK 10000000 k92054 [k92134] c92054 (ag_cons g92134 ag_nil)
def c91747 : checkCut DD T 10000000 k91747 [] = true := by decide +kernel
theorem g91747 : Good DD k91747 :=
  checkCut_sound T dOK 10000000 k91747 [] c91747 ag_nil
def c91496 : checkCut DD T 10000000 k91496 [] = true := by decide +kernel
theorem g91496 : Good DD k91496 :=
  checkCut_sound T dOK 10000000 k91496 [] c91496 ag_nil
def c91113 : checkCut DD T 10000000 k91113 [] = true := by decide +kernel
theorem g91113 : Good DD k91113 :=
  checkCut_sound T dOK 10000000 k91113 [] c91113 ag_nil
def c90698 : checkCut DD T 10000000 k90698 [k91113, k91496] = true := by decide +kernel
theorem g90698 : Good DD k90698 :=
  checkCut_sound T dOK 10000000 k90698 [k91113, k91496] c90698 (ag_cons g91113 (ag_cons g91496 ag_nil))
def c90100 : checkCut DD T 10000000 k90100 [k90698, k91747] = true := by decide +kernel
theorem g90100 : Good DD k90100 :=
  checkCut_sound T dOK 10000000 k90100 [k90698, k91747] c90100 (ag_cons g90698 (ag_cons g91747 ag_nil))
def c89239 : checkCut DD T 10000000 k89239 [] = true := by decide +kernel
theorem g89239 : Good DD k89239 :=
  checkCut_sound T dOK 10000000 k89239 [] c89239 ag_nil
def c89192 : checkCut DD T 10000000 k89192 [k89239] = true := by decide +kernel
theorem g89192 : Good DD k89192 :=
  checkCut_sound T dOK 10000000 k89192 [k89239] c89192 (ag_cons g89239 ag_nil)
def c88725 : checkCut DD T 10000000 k88725 [] = true := by decide +kernel
theorem g88725 : Good DD k88725 :=
  checkCut_sound T dOK 10000000 k88725 [] c88725 ag_nil
def c88155 : checkCut DD T 10000000 k88155 [k88725] = true := by decide +kernel
theorem g88155 : Good DD k88155 :=
  checkCut_sound T dOK 10000000 k88155 [k88725] c88155 (ag_cons g88725 ag_nil)
def c87554 : checkCut DD T 10000000 k87554 [] = true := by decide +kernel
theorem g87554 : Good DD k87554 :=
  checkCut_sound T dOK 10000000 k87554 [] c87554 ag_nil
def c87553 : checkCut DD T 10000000 k87553 [k87554, k88155, k89192, k90100] = true := by decide +kernel
theorem g87553 : Good DD k87553 :=
  checkCut_sound T dOK 10000000 k87553 [k87554, k88155, k89192, k90100] c87553 (ag_cons g87554 (ag_cons g88155 (ag_cons g89192 (ag_cons g90100 ag_nil))))
def c87132 : checkCut DD T 10000000 k87132 [] = true := by decide +kernel
theorem g87132 : Good DD k87132 :=
  checkCut_sound T dOK 10000000 k87132 [] c87132 ag_nil
def c86049 : checkCut DD T 10000000 k86049 [] = true := by decide +kernel
theorem g86049 : Good DD k86049 :=
  checkCut_sound T dOK 10000000 k86049 [] c86049 ag_nil
def c86005 : checkCut DD T 10000000 k86005 [k86049] = true := by decide +kernel
theorem g86005 : Good DD k86005 :=
  checkCut_sound T dOK 10000000 k86005 [k86049] c86005 (ag_cons g86049 ag_nil)
def c84799 : checkCut DD T 10000000 k84799 [] = true := by decide +kernel
theorem g84799 : Good DD k84799 :=
  checkCut_sound T dOK 10000000 k84799 [] c84799 ag_nil
def c84655 : checkCut DD T 10000000 k84655 [k84799] = true := by decide +kernel
theorem g84655 : Good DD k84655 :=
  checkCut_sound T dOK 10000000 k84655 [k84799] c84655 (ag_cons g84799 ag_nil)
def c84652 : checkCut DD T 10000000 k84652 [k84655, k86005, k87132, k87553, k92054] = true := by decide +kernel
theorem g84652 : Good DD k84652 :=
  checkCut_sound T dOK 10000000 k84652 [k84655, k86005, k87132, k87553, k92054] c84652 (ag_cons g84655 (ag_cons g86005 (ag_cons g87132 (ag_cons g87553 (ag_cons g92054 ag_nil)))))
def c84634 : checkCut DD T 10000000 k84634 [k84652, k93004] = true := by decide +kernel
theorem g84634 : Good DD k84634 :=
  checkCut_sound T dOK 10000000 k84634 [k84652, k93004] c84634 (ag_cons g84652 (ag_cons g93004 ag_nil))
def c83978 : checkCut DD T 10000000 k83978 [] = true := by decide +kernel
theorem g83978 : Good DD k83978 :=
  checkCut_sound T dOK 10000000 k83978 [] c83978 ag_nil
def c83421 : checkCut DD T 10000000 k83421 [] = true := by decide +kernel
theorem g83421 : Good DD k83421 :=
  checkCut_sound T dOK 10000000 k83421 [] c83421 ag_nil
def c83064 : checkCut DD T 10000000 k83064 [] = true := by decide +kernel
theorem g83064 : Good DD k83064 :=
  checkCut_sound T dOK 10000000 k83064 [] c83064 ag_nil
def c82764 : checkCut DD T 10000000 k82764 [] = true := by decide +kernel
theorem g82764 : Good DD k82764 :=
  checkCut_sound T dOK 10000000 k82764 [] c82764 ag_nil
def c82763 : checkCut DD T 10000000 k82763 [k82764, k83064, k83421] = true := by decide +kernel
theorem g82763 : Good DD k82763 :=
  checkCut_sound T dOK 10000000 k82763 [k82764, k83064, k83421] c82763 (ag_cons g82764 (ag_cons g83064 (ag_cons g83421 ag_nil)))
def c82282 : checkCut DD T 10000000 k82282 [] = true := by decide +kernel
theorem g82282 : Good DD k82282 :=
  checkCut_sound T dOK 10000000 k82282 [] c82282 ag_nil
def c81887 : checkCut DD T 10000000 k81887 [] = true := by decide +kernel
theorem g81887 : Good DD k81887 :=
  checkCut_sound T dOK 10000000 k81887 [] c81887 ag_nil
def c81627 : checkCut DD T 10000000 k81627 [k81887, k82282] = true := by decide +kernel
theorem g81627 : Good DD k81627 :=
  checkCut_sound T dOK 10000000 k81627 [k81887, k82282] c81627 (ag_cons g81887 (ag_cons g82282 ag_nil))
def c81221 : checkCut DD T 10000000 k81221 [] = true := by decide +kernel
theorem g81221 : Good DD k81221 :=
  checkCut_sound T dOK 10000000 k81221 [] c81221 ag_nil
def c80757 : checkCut DD T 10000000 k80757 [k81221] = true := by decide +kernel
theorem g80757 : Good DD k80757 :=
  checkCut_sound T dOK 10000000 k80757 [k81221] c80757 (ag_cons g81221 ag_nil)
def c79778 : checkCut DD T 10000000 k79778 [] = true := by decide +kernel
theorem g79778 : Good DD k79778 :=
  checkCut_sound T dOK 10000000 k79778 [] c79778 ag_nil
def c79602 : checkCut DD T 10000000 k79602 [k79778] = true := by decide +kernel
theorem g79602 : Good DD k79602 :=
  checkCut_sound T dOK 10000000 k79602 [k79778] c79602 (ag_cons g79778 ag_nil)
def c78893 : checkCut DD T 10000000 k78893 [] = true := by decide +kernel
theorem g78893 : Good DD k78893 :=
  checkCut_sound T dOK 10000000 k78893 [] c78893 ag_nil
def c78892 : checkCut DD T 10000000 k78892 [k78893, k79602, k80757, k81627, k82763, k83978] = true := by decide +kernel
theorem g78892 : Good DD k78892 :=
  checkCut_sound T dOK 10000000 k78892 [k78893, k79602, k80757, k81627, k82763, k83978] c78892 (ag_cons g78893 (ag_cons g79602 (ag_cons g80757 (ag_cons g81627 (ag_cons g82763 (ag_cons g83978 ag_nil))))))
def c78195 : checkCut DD T 10000000 k78195 [] = true := by decide +kernel
theorem g78195 : Good DD k78195 :=
  checkCut_sound T dOK 10000000 k78195 [] c78195 ag_nil
def c77592 : checkCut DD T 10000000 k77592 [] = true := by decide +kernel
theorem g77592 : Good DD k77592 :=
  checkCut_sound T dOK 10000000 k77592 [] c77592 ag_nil
def c77154 : checkCut DD T 10000000 k77154 [k77592] = true := by decide +kernel
theorem g77154 : Good DD k77154 :=
  checkCut_sound T dOK 10000000 k77154 [k77592] c77154 (ag_cons g77592 ag_nil)
def c76360 : checkCut DD T 10000000 k76360 [] = true := by decide +kernel
theorem g76360 : Good DD k76360 :=
  checkCut_sound T dOK 10000000 k76360 [] c76360 ag_nil
def c75877 : checkCut DD T 10000000 k75877 [] = true := by decide +kernel
theorem g75877 : Good DD k75877 :=
  checkCut_sound T dOK 10000000 k75877 [] c75877 ag_nil
def c75672 : checkCut DD T 10000000 k75672 [k75877, k76360] = true := by decide +kernel
theorem g75672 : Good DD k75672 :=
  checkCut_sound T dOK 10000000 k75672 [k75877, k76360] c75672 (ag_cons g75877 (ag_cons g76360 ag_nil))
def c75225 : checkCut DD T 10000000 k75225 [k75672] = true := by decide +kernel
theorem g75225 : Good DD k75225 :=
  checkCut_sound T dOK 10000000 k75225 [k75672] c75225 (ag_cons g75672 ag_nil)
def c74809 : checkCut DD T 10000000 k74809 [k75225, k77154] = true := by decide +kernel
theorem g74809 : Good DD k74809 :=
  checkCut_sound T dOK 10000000 k74809 [k75225, k77154] c74809 (ag_cons g75225 (ag_cons g77154 ag_nil))
def c74238 : checkCut DD T 10000000 k74238 [] = true := by decide +kernel
theorem g74238 : Good DD k74238 :=
  checkCut_sound T dOK 10000000 k74238 [] c74238 ag_nil
def c73929 : checkCut DD T 10000000 k73929 [k74238, k74809, k78195, k78892] = true := by decide +kernel
theorem g73929 : Good DD k73929 :=
  checkCut_sound T dOK 10000000 k73929 [k74238, k74809, k78195, k78892] c73929 (ag_cons g74238 (ag_cons g74809 (ag_cons g78195 (ag_cons g78892 ag_nil))))
def c72855 : checkCut DD T 10000000 k72855 [] = true := by decide +kernel
theorem g72855 : Good DD k72855 :=
  checkCut_sound T dOK 10000000 k72855 [] c72855 ag_nil
def c72758 : checkCut DD T 10000000 k72758 [k72855] = true := by decide +kernel
theorem g72758 : Good DD k72758 :=
  checkCut_sound T dOK 10000000 k72758 [k72855] c72758 (ag_cons g72855 ag_nil)
def c72647 : checkCut DD T 10000000 k72647 [k72758, k73929] = true := by decide +kernel
theorem g72647 : Good DD k72647 :=
  checkCut_sound T dOK 10000000 k72647 [k72758, k73929] c72647 (ag_cons g72758 (ag_cons g73929 ag_nil))
def c72622 : checkCut DD T 10000000 k72622 [k72647, k84634] = true := by decide +kernel
theorem g72622 : Good DD k72622 :=
  checkCut_sound T dOK 10000000 k72622 [k72647, k84634] c72622 (ag_cons g72647 (ag_cons g84634 ag_nil))
def c71010 : checkCut DD T 10000000 k71010 [] = true := by decide +kernel
theorem g71010 : Good DD k71010 :=
  checkCut_sound T dOK 10000000 k71010 [] c71010 ag_nil
def c70025 : checkCut DD T 10000000 k70025 [] = true := by decide +kernel
theorem g70025 : Good DD k70025 :=
  checkCut_sound T dOK 10000000 k70025 [] c70025 ag_nil
def c70024 : checkCut DD T 10000000 k70024 [k70025] = true := by decide +kernel
theorem g70024 : Good DD k70024 :=
  checkCut_sound T dOK 10000000 k70024 [k70025] c70024 (ag_cons g70025 ag_nil)
def c69302 : checkCut DD T 10000000 k69302 [k70024, k71010] = true := by decide +kernel
theorem g69302 : Good DD k69302 :=
  checkCut_sound T dOK 10000000 k69302 [k70024, k71010] c69302 (ag_cons g70024 (ag_cons g71010 ag_nil))
def c68509 : checkCut DD T 10000000 k68509 [] = true := by decide +kernel
theorem g68509 : Good DD k68509 :=
  checkCut_sound T dOK 10000000 k68509 [] c68509 ag_nil
def c68240 : checkCut DD T 10000000 k68240 [k68509, k69302] = true := by decide +kernel
theorem g68240 : Good DD k68240 :=
  checkCut_sound T dOK 10000000 k68240 [k68509, k69302] c68240 (ag_cons g68509 (ag_cons g69302 ag_nil))
def c68058 : checkCut DD T 10000000 k68058 [k68240] = true := by decide +kernel
theorem g68058 : Good DD k68058 :=
  checkCut_sound T dOK 10000000 k68058 [k68240] c68058 (ag_cons g68240 ag_nil)
def c67639 : checkCut DD T 10000000 k67639 [] = true := by decide +kernel
theorem g67639 : Good DD k67639 :=
  checkCut_sound T dOK 10000000 k67639 [] c67639 ag_nil
def c67229 : checkCut DD T 10000000 k67229 [k67639] = true := by decide +kernel
theorem g67229 : Good DD k67229 :=
  checkCut_sound T dOK 10000000 k67229 [k67639] c67229 (ag_cons g67639 ag_nil)
def c66581 : checkCut DD T 10000000 k66581 [] = true := by decide +kernel
theorem g66581 : Good DD k66581 :=
  checkCut_sound T dOK 10000000 k66581 [] c66581 ag_nil
def c65520 : checkCut DD T 10000000 k65520 [] = true := by decide +kernel
theorem g65520 : Good DD k65520 :=
  checkCut_sound T dOK 10000000 k65520 [] c65520 ag_nil
def c65241 : checkCut DD T 10000000 k65241 [k65520] = true := by decide +kernel
theorem g65241 : Good DD k65241 :=
  checkCut_sound T dOK 10000000 k65241 [k65520] c65241 (ag_cons g65520 ag_nil)
def c64990 : checkCut DD T 10000000 k64990 [k65241] = true := by decide +kernel
theorem g64990 : Good DD k64990 :=
  checkCut_sound T dOK 10000000 k64990 [k65241] c64990 (ag_cons g65241 ag_nil)
def c64657 : checkCut DD T 10000000 k64657 [k64990, k66581] = true := by decide +kernel
theorem g64657 : Good DD k64657 :=
  checkCut_sound T dOK 10000000 k64657 [k64990, k66581] c64657 (ag_cons g64990 (ag_cons g66581 ag_nil))
def c63558 : checkCut DD T 10000000 k63558 [] = true := by decide +kernel
theorem g63558 : Good DD k63558 :=
  checkCut_sound T dOK 10000000 k63558 [] c63558 ag_nil
def c63557 : checkCut DD T 10000000 k63557 [k63558, k64657, k67229] = true := by decide +kernel
theorem g63557 : Good DD k63557 :=
  checkCut_sound T dOK 10000000 k63557 [k63558, k64657, k67229] c63557 (ag_cons g63558 (ag_cons g64657 (ag_cons g67229 ag_nil)))
def c63313 : checkCut DD T 10000000 k63313 [k63557, k68058, k72622, k94484, k99190] = true := by decide +kernel
theorem g63313 : Good DD k63313 :=
  checkCut_sound T dOK 10000000 k63313 [k63557, k68058, k72622, k94484, k99190] c63313 (ag_cons g63557 (ag_cons g68058 (ag_cons g72622 (ag_cons g94484 (ag_cons g99190 ag_nil)))))
def c62444 : checkCut DD T 10000000 k62444 [] = true := by decide +kernel
theorem g62444 : Good DD k62444 :=
  checkCut_sound T dOK 10000000 k62444 [] c62444 ag_nil
def c61999 : checkCut DD T 10000000 k61999 [] = true := by decide +kernel
theorem g61999 : Good DD k61999 :=
  checkCut_sound T dOK 10000000 k61999 [] c61999 ag_nil
def c61428 : checkCut DD T 10000000 k61428 [] = true := by decide +kernel
theorem g61428 : Good DD k61428 :=
  checkCut_sound T dOK 10000000 k61428 [] c61428 ag_nil
def c61118 : checkCut DD T 10000000 k61118 [k61428] = true := by decide +kernel
theorem g61118 : Good DD k61118 :=
  checkCut_sound T dOK 10000000 k61118 [k61428] c61118 (ag_cons g61428 ag_nil)
def c59771 : checkCut DD T 10000000 k59771 [] = true := by decide +kernel
theorem g59771 : Good DD k59771 :=
  checkCut_sound T dOK 10000000 k59771 [] c59771 ag_nil
def c59582 : checkCut DD T 10000000 k59582 [k59771] = true := by decide +kernel
theorem g59582 : Good DD k59582 :=
  checkCut_sound T dOK 10000000 k59582 [k59771] c59582 (ag_cons g59771 ag_nil)
def c59127 : checkCut DD T 10000000 k59127 [k59582] = true := by decide +kernel
theorem g59127 : Good DD k59127 :=
  checkCut_sound T dOK 10000000 k59127 [k59582] c59127 (ag_cons g59582 ag_nil)
def c58458 : checkCut DD T 10000000 k58458 [] = true := by decide +kernel
theorem g58458 : Good DD k58458 :=
  checkCut_sound T dOK 10000000 k58458 [] c58458 ag_nil
def c58107 : checkCut DD T 10000000 k58107 [] = true := by decide +kernel
theorem g58107 : Good DD k58107 :=
  checkCut_sound T dOK 10000000 k58107 [] c58107 ag_nil
def c57543 : checkCut DD T 10000000 k57543 [k58107] = true := by decide +kernel
theorem g57543 : Good DD k57543 :=
  checkCut_sound T dOK 10000000 k57543 [k58107] c57543 (ag_cons g58107 ag_nil)
def c57059 : checkCut DD T 10000000 k57059 [] = true := by decide +kernel
theorem g57059 : Good DD k57059 :=
  checkCut_sound T dOK 10000000 k57059 [] c57059 ag_nil
def c56369 : checkCut DD T 10000000 k56369 [] = true := by decide +kernel
theorem g56369 : Good DD k56369 :=
  checkCut_sound T dOK 10000000 k56369 [] c56369 ag_nil
def c56235 : checkCut DD T 10000000 k56235 [k56369] = true := by decide +kernel
theorem g56235 : Good DD k56235 :=
  checkCut_sound T dOK 10000000 k56235 [k56369] c56235 (ag_cons g56369 ag_nil)
def c55912 : checkCut DD T 10000000 k55912 [k56235, k57059] = true := by decide +kernel
theorem g55912 : Good DD k55912 :=
  checkCut_sound T dOK 10000000 k55912 [k56235, k57059] c55912 (ag_cons g56235 (ag_cons g57059 ag_nil))
def c55557 : checkCut DD T 10000000 k55557 [] = true := by decide +kernel
theorem g55557 : Good DD k55557 :=
  checkCut_sound T dOK 10000000 k55557 [] c55557 ag_nil
def c55175 : checkCut DD T 10000000 k55175 [] = true := by decide +kernel
theorem g55175 : Good DD k55175 :=
  checkCut_sound T dOK 10000000 k55175 [] c55175 ag_nil
def c54247 : checkCut DD T 10000000 k54247 [] = true := by decide +kernel
theorem g54247 : Good DD k54247 :=
  checkCut_sound T dOK 10000000 k54247 [] c54247 ag_nil
def c54123 : checkCut DD T 10000000 k54123 [k54247] = true := by decide +kernel
theorem g54123 : Good DD k54123 :=
  checkCut_sound T dOK 10000000 k54123 [k54247] c54123 (ag_cons g54247 ag_nil)
def c53834 : checkCut DD T 10000000 k53834 [k54123, k55175, k55557] = true := by decide +kernel
theorem g53834 : Good DD k53834 :=
  checkCut_sound T dOK 10000000 k53834 [k54123, k55175, k55557] c53834 (ag_cons g54123 (ag_cons g55175 (ag_cons g55557 ag_nil)))
def c53440 : checkCut DD T 10000000 k53440 [k53834, k55912, k57543] = true := by decide +kernel
theorem g53440 : Good DD k53440 :=
  checkCut_sound T dOK 10000000 k53440 [k53834, k55912, k57543] c53440 (ag_cons g53834 (ag_cons g55912 (ag_cons g57543 ag_nil)))
def c53439 : checkCut DD T 10000000 k53439 [k53440, k58458, k59127] = true := by decide +kernel
theorem g53439 : Good DD k53439 :=
  checkCut_sound T dOK 10000000 k53439 [k53440, k58458, k59127] c53439 (ag_cons g53440 (ag_cons g58458 (ag_cons g59127 ag_nil)))
def c52802 : checkCut DD T 10000000 k52802 [] = true := by decide +kernel
theorem g52802 : Good DD k52802 :=
  checkCut_sound T dOK 10000000 k52802 [] c52802 ag_nil
def c51937 : checkCut DD T 10000000 k51937 [] = true := by decide +kernel
theorem g51937 : Good DD k51937 :=
  checkCut_sound T dOK 10000000 k51937 [] c51937 ag_nil
def c51441 : checkCut DD T 10000000 k51441 [] = true := by decide +kernel
theorem g51441 : Good DD k51441 :=
  checkCut_sound T dOK 10000000 k51441 [] c51441 ag_nil
def c51439 : checkCut DD T 10000000 k51439 [k51441, k51937, k52802] = true := by decide +kernel
theorem g51439 : Good DD k51439 :=
  checkCut_sound T dOK 10000000 k51439 [k51441, k51937, k52802] c51439 (ag_cons g51441 (ag_cons g51937 (ag_cons g52802 ag_nil)))
def c50243 : checkCut DD T 10000000 k50243 [] = true := by decide +kernel
theorem g50243 : Good DD k50243 :=
  checkCut_sound T dOK 10000000 k50243 [] c50243 ag_nil
def c49414 : checkCut DD T 10000000 k49414 [] = true := by decide +kernel
theorem g49414 : Good DD k49414 :=
  checkCut_sound T dOK 10000000 k49414 [] c49414 ag_nil
def c49102 : checkCut DD T 10000000 k49102 [] = true := by decide +kernel
theorem g49102 : Good DD k49102 :=
  checkCut_sound T dOK 10000000 k49102 [] c49102 ag_nil
def c48706 : checkCut DD T 10000000 k48706 [k49102, k49414] = true := by decide +kernel
theorem g48706 : Good DD k48706 :=
  checkCut_sound T dOK 10000000 k48706 [k49102, k49414] c48706 (ag_cons g49102 (ag_cons g49414 ag_nil))
def c48265 : checkCut DD T 10000000 k48265 [k48706] = true := by decide +kernel
theorem g48265 : Good DD k48265 :=
  checkCut_sound T dOK 10000000 k48265 [k48706] c48265 (ag_cons g48706 ag_nil)
def c48264 : checkCut DD T 10000000 k48264 [k48265, k50243] = true := by decide +kernel
theorem g48264 : Good DD k48264 :=
  checkCut_sound T dOK 10000000 k48264 [k48265, k50243] c48264 (ag_cons g48265 (ag_cons g50243 ag_nil))
def c48083 : checkCut DD T 10000000 k48083 [k48264] = true := by decide +kernel
theorem g48083 : Good DD k48083 :=
  checkCut_sound T dOK 10000000 k48083 [k48264] c48083 (ag_cons g48264 ag_nil)
def c48051 : checkCut DD T 10000000 k48051 [k48083, k51439, k53439, k61118, k61999, k62444] = true := by decide +kernel
theorem g48051 : Good DD k48051 :=
  checkCut_sound T dOK 10000000 k48051 [k48083, k51439, k53439, k61118, k61999, k62444] c48051 (ag_cons g48083 (ag_cons g51439 (ag_cons g53439 (ag_cons g61118 (ag_cons g61999 (ag_cons g62444 ag_nil))))))
def c47053 : checkCut DD T 10000000 k47053 [] = true := by decide +kernel
theorem g47053 : Good DD k47053 :=
  checkCut_sound T dOK 10000000 k47053 [] c47053 ag_nil
def c46455 : checkCut DD T 10000000 k46455 [] = true := by decide +kernel
theorem g46455 : Good DD k46455 :=
  checkCut_sound T dOK 10000000 k46455 [] c46455 ag_nil
def c46005 : checkCut DD T 10000000 k46005 [k46455] = true := by decide +kernel
theorem g46005 : Good DD k46005 :=
  checkCut_sound T dOK 10000000 k46005 [k46455] c46005 (ag_cons g46455 ag_nil)
def c45502 : checkCut DD T 10000000 k45502 [k46005] = true := by decide +kernel
theorem g45502 : Good DD k45502 :=
  checkCut_sound T dOK 10000000 k45502 [k46005] c45502 (ag_cons g46005 ag_nil)
def c45054 : checkCut DD T 10000000 k45054 [k45502, k47053] = true := by decide +kernel
theorem g45054 : Good DD k45054 :=
  checkCut_sound T dOK 10000000 k45054 [k45502, k47053] c45054 (ag_cons g45502 (ag_cons g47053 ag_nil))
def c43952 : checkCut DD T 10000000 k43952 [] = true := by decide +kernel
theorem g43952 : Good DD k43952 :=
  checkCut_sound T dOK 10000000 k43952 [] c43952 ag_nil
def c43947 : checkCut DD T 10000000 k43947 [k43952] = true := by decide +kernel
theorem g43947 : Good DD k43947 :=
  checkCut_sound T dOK 10000000 k43947 [k43952] c43947 (ag_cons g43952 ag_nil)
def c43946 : checkCut DD T 10000000 k43946 [k43947, k45054] = true := by decide +kernel
theorem g43946 : Good DD k43946 :=
  checkCut_sound T dOK 10000000 k43946 [k43947, k45054] c43946 (ag_cons g43947 (ag_cons g45054 ag_nil))
def c43442 : checkCut DD T 10000000 k43442 [] = true := by decide +kernel
theorem g43442 : Good DD k43442 :=
  checkCut_sound T dOK 10000000 k43442 [] c43442 ag_nil
def c42487 : checkCut DD T 10000000 k42487 [] = true := by decide +kernel
theorem g42487 : Good DD k42487 :=
  checkCut_sound T dOK 10000000 k42487 [] c42487 ag_nil
def c42450 : checkCut DD T 10000000 k42450 [k42487, k43442] = true := by decide +kernel
theorem g42450 : Good DD k42450 :=
  checkCut_sound T dOK 10000000 k42450 [k42487, k43442] c42450 (ag_cons g42487 (ag_cons g43442 ag_nil))
def c42191 : checkCut DD T 10000000 k42191 [k42450, k43946, k48051] = true := by decide +kernel
theorem g42191 : Good DD k42191 :=
  checkCut_sound T dOK 10000000 k42191 [k42450, k43946, k48051] c42191 (ag_cons g42450 (ag_cons g43946 (ag_cons g48051 ag_nil)))
def c41704 : checkCut DD T 10000000 k41704 [] = true := by decide +kernel
theorem g41704 : Good DD k41704 :=
  checkCut_sound T dOK 10000000 k41704 [] c41704 ag_nil
def c41529 : checkCut DD T 10000000 k41529 [] = true := by decide +kernel
theorem g41529 : Good DD k41529 :=
  checkCut_sound T dOK 10000000 k41529 [] c41529 ag_nil
def c41036 : checkCut DD T 10000000 k41036 [] = true := by decide +kernel
theorem g41036 : Good DD k41036 :=
  checkCut_sound T dOK 10000000 k41036 [] c41036 ag_nil
def c40825 : checkCut DD T 10000000 k40825 [k41036] = true := by decide +kernel
theorem g40825 : Good DD k40825 :=
  checkCut_sound T dOK 10000000 k40825 [k41036] c40825 (ag_cons g41036 ag_nil)
def c40355 : checkCut DD T 10000000 k40355 [] = true := by decide +kernel
theorem g40355 : Good DD k40355 :=
  checkCut_sound T dOK 10000000 k40355 [] c40355 ag_nil
def c39745 : checkCut DD T 10000000 k39745 [] = true := by decide +kernel
theorem g39745 : Good DD k39745 :=
  checkCut_sound T dOK 10000000 k39745 [] c39745 ag_nil
def c39232 : checkCut DD T 10000000 k39232 [] = true := by decide +kernel
theorem g39232 : Good DD k39232 :=
  checkCut_sound T dOK 10000000 k39232 [] c39232 ag_nil
def c39021 : checkCut DD T 10000000 k39021 [k39232, k39745, k40355] = true := by decide +kernel
theorem g39021 : Good DD k39021 :=
  checkCut_sound T dOK 10000000 k39021 [k39232, k39745, k40355] c39021 (ag_cons g39232 (ag_cons g39745 (ag_cons g40355 ag_nil)))
def c38628 : checkCut DD T 10000000 k38628 [k39021] = true := by decide +kernel
theorem g38628 : Good DD k38628 :=
  checkCut_sound T dOK 10000000 k38628 [k39021] c38628 (ag_cons g39021 ag_nil)
def c37521 : checkCut DD T 10000000 k37521 [] = true := by decide +kernel
theorem g37521 : Good DD k37521 :=
  checkCut_sound T dOK 10000000 k37521 [] c37521 ag_nil
def c37209 : checkCut DD T 10000000 k37209 [] = true := by decide +kernel
theorem g37209 : Good DD k37209 :=
  checkCut_sound T dOK 10000000 k37209 [] c37209 ag_nil
def c37054 : checkCut DD T 10000000 k37054 [] = true := by decide +kernel
theorem g37054 : Good DD k37054 :=
  checkCut_sound T dOK 10000000 k37054 [] c37054 ag_nil
def c36512 : checkCut DD T 10000000 k36512 [] = true := by decide +kernel
theorem g36512 : Good DD k36512 :=
  checkCut_sound T dOK 10000000 k36512 [] c36512 ag_nil
def c35964 : checkCut DD T 10000000 k35964 [] = true := by decide +kernel
theorem g35964 : Good DD k35964 :=
  checkCut_sound T dOK 10000000 k35964 [] c35964 ag_nil
def c35881 : checkCut DD T 10000000 k35881 [k35964, k36512, k37054, k37209] = true := by decide +kernel
theorem g35881 : Good DD k35881 :=
  checkCut_sound T dOK 10000000 k35881 [k35964, k36512, k37054, k37209] c35881 (ag_cons g35964 (ag_cons g36512 (ag_cons g37054 (ag_cons g37209 ag_nil))))
def c35500 : checkCut DD T 10000000 k35500 [] = true := by decide +kernel
theorem g35500 : Good DD k35500 :=
  checkCut_sound T dOK 10000000 k35500 [] c35500 ag_nil
def c35185 : checkCut DD T 10000000 k35185 [k35500] = true := by decide +kernel
theorem g35185 : Good DD k35185 :=
  checkCut_sound T dOK 10000000 k35185 [k35500] c35185 (ag_cons g35500 ag_nil)
def c34915 : checkCut DD T 10000000 k34915 [] = true := by decide +kernel
theorem g34915 : Good DD k34915 :=
  checkCut_sound T dOK 10000000 k34915 [] c34915 ag_nil
def c34590 : checkCut DD T 10000000 k34590 [] = true := by decide +kernel
theorem g34590 : Good DD k34590 :=
  checkCut_sound T dOK 10000000 k34590 [] c34590 ag_nil
def c34359 : checkCut DD T 10000000 k34359 [] = true := by decide +kernel
theorem g34359 : Good DD k34359 :=
  checkCut_sound T dOK 10000000 k34359 [] c34359 ag_nil
def c34275 : checkCut DD T 10000000 k34275 [k34359, k34590, k34915] = true := by decide +kernel
theorem g34275 : Good DD k34275 :=
  checkCut_sound T dOK 10000000 k34275 [k34359, k34590, k34915] c34275 (ag_cons g34359 (ag_cons g34590 (ag_cons g34915 ag_nil)))
def c33633 : checkCut DD T 10000000 k33633 [] = true := by decide +kernel
theorem g33633 : Good DD k33633 :=
  checkCut_sound T dOK 10000000 k33633 [] c33633 ag_nil
def c33359 : checkCut DD T 10000000 k33359 [] = true := by decide +kernel
theorem g33359 : Good DD k33359 :=
  checkCut_sound T dOK 10000000 k33359 [] c33359 ag_nil
def c32931 : checkCut DD T 10000000 k32931 [] = true := by decide +kernel
theorem g32931 : Good DD k32931 :=
  checkCut_sound T dOK 10000000 k32931 [] c32931 ag_nil
def c32416 : checkCut DD T 10000000 k32416 [k32931, k33359, k33633] = true := by decide +kernel
theorem g32416 : Good DD k32416 :=
  checkCut_sound T dOK 10000000 k32416 [k32931, k33359, k33633] c32416 (ag_cons g32931 (ag_cons g33359 (ag_cons g33633 ag_nil)))
def c31439 : checkCut DD T 10000000 k31439 [] = true := by decide +kernel
theorem g31439 : Good DD k31439 :=
  checkCut_sound T dOK 10000000 k31439 [] c31439 ag_nil
def c31119 : checkCut DD T 10000000 k31119 [] = true := by decide +kernel
theorem g31119 : Good DD k31119 :=
  checkCut_sound T dOK 10000000 k31119 [] c31119 ag_nil
def c30881 : checkCut DD T 10000000 k30881 [k31119] = true := by decide +kernel
theorem g30881 : Good DD k30881 :=
  checkCut_sound T dOK 10000000 k30881 [k31119] c30881 (ag_cons g31119 ag_nil)
def c30384 : checkCut DD T 10000000 k30384 [] = true := by decide +kernel
theorem g30384 : Good DD k30384 :=
  checkCut_sound T dOK 10000000 k30384 [] c30384 ag_nil
def c30071 : checkCut DD T 10000000 k30071 [k30384, k30881, k31439] = true := by decide +kernel
theorem g30071 : Good DD k30071 :=
  checkCut_sound T dOK 10000000 k30071 [k30384, k30881, k31439] c30071 (ag_cons g30384 (ag_cons g30881 (ag_cons g31439 ag_nil)))
def c29566 : checkCut DD T 10000000 k29566 [] = true := by decide +kernel
theorem g29566 : Good DD k29566 :=
  checkCut_sound T dOK 10000000 k29566 [] c29566 ag_nil
def c29393 : checkCut DD T 10000000 k29393 [k29566] = true := by decide +kernel
theorem g29393 : Good DD k29393 :=
  checkCut_sound T dOK 10000000 k29393 [k29566] c29393 (ag_cons g29566 ag_nil)
def c29392 : checkCut DD T 10000000 k29392 [k29393, k30071, k32416] = true := by decide +kernel
theorem g29392 : Good DD k29392 :=
  checkCut_sound T dOK 10000000 k29392 [k29393, k30071, k32416] c29392 (ag_cons g29393 (ag_cons g30071 (ag_cons g32416 ag_nil)))
def c29090 : checkCut DD T 10000000 k29090 [] = true := by decide +kernel
theorem g29090 : Good DD k29090 :=
  checkCut_sound T dOK 10000000 k29090 [] c29090 ag_nil
def c28991 : checkCut DD T 10000000 k28991 [k29090, k29392, k34275] = true := by decide +kernel
theorem g28991 : Good DD k28991 :=
  checkCut_sound T dOK 10000000 k28991 [k29090, k29392, k34275] c28991 (ag_cons g29090 (ag_cons g29392 (ag_cons g34275 ag_nil)))
def c28678 : checkCut DD T 10000000 k28678 [] = true := by decide +kernel
theorem g28678 : Good DD k28678 :=
  checkCut_sound T dOK 10000000 k28678 [] c28678 ag_nil
def c28012 : checkCut DD T 10000000 k28012 [] = true := by decide +kernel
theorem g28012 : Good DD k28012 :=
  checkCut_sound T dOK 10000000 k28012 [] c28012 ag_nil
def c27391 : checkCut DD T 10000000 k27391 [] = true := by decide +kernel
theorem g27391 : Good DD k27391 :=
  checkCut_sound T dOK 10000000 k27391 [] c27391 ag_nil
def c27390 : checkCut DD T 10000000 k27390 [k27391, k28012, k28678] = true := by decide +kernel
theorem g27390 : Good DD k27390 :=
  checkCut_sound T dOK 10000000 k27390 [k27391, k28012, k28678] c27390 (ag_cons g27391 (ag_cons g28012 (ag_cons g28678 ag_nil)))
def c26728 : checkCut DD T 10000000 k26728 [] = true := by decide +kernel
theorem g26728 : Good DD k26728 :=
  checkCut_sound T dOK 10000000 k26728 [] c26728 ag_nil
def c26077 : checkCut DD T 10000000 k26077 [] = true := by decide +kernel
theorem g26077 : Good DD k26077 :=
  checkCut_sound T dOK 10000000 k26077 [] c26077 ag_nil
def c25530 : checkCut DD T 10000000 k25530 [k26077, k26728] = true := by decide +kernel
theorem g25530 : Good DD k25530 :=
  checkCut_sound T dOK 10000000 k25530 [k26077, k26728] c25530 (ag_cons g26077 (ag_cons g26728 ag_nil))
def c24538 : checkCut DD T 10000000 k24538 [] = true := by decide +kernel
theorem g24538 : Good DD k24538 :=
  checkCut_sound T dOK 10000000 k24538 [] c24538 ag_nil
def c23679 : checkCut DD T 10000000 k23679 [] = true := by decide +kernel
theorem g23679 : Good DD k23679 :=
  checkCut_sound T dOK 10000000 k23679 [] c23679 ag_nil
def c23290 : checkCut DD T 10000000 k23290 [] = true := by decide +kernel
theorem g23290 : Good DD k23290 :=
  checkCut_sound T dOK 10000000 k23290 [] c23290 ag_nil
def c23286 : checkCut DD T 10000000 k23286 [k23290, k23679, k24538] = true := by decide +kernel
theorem g23286 : Good DD k23286 :=
  checkCut_sound T dOK 10000000 k23286 [k23290, k23679, k24538] c23286 (ag_cons g23290 (ag_cons g23679 (ag_cons g24538 ag_nil)))
def c22740 : checkCut DD T 10000000 k22740 [] = true := by decide +kernel
theorem g22740 : Good DD k22740 :=
  checkCut_sound T dOK 10000000 k22740 [] c22740 ag_nil
def c22739 : checkCut DD T 10000000 k22739 [k22740, k23286, k25530, k27390, k28991, k35185] = true := by decide +kernel
theorem g22739 : Good DD k22739 :=
  checkCut_sound T dOK 10000000 k22739 [k22740, k23286, k25530, k27390, k28991, k35185] c22739 (ag_cons g22740 (ag_cons g23286 (ag_cons g25530 (ag_cons g27390 (ag_cons g28991 (ag_cons g35185 ag_nil))))))
def c22107 : checkCut DD T 10000000 k22107 [] = true := by decide +kernel
theorem g22107 : Good DD k22107 :=
  checkCut_sound T dOK 10000000 k22107 [] c22107 ag_nil
def c21820 : checkCut DD T 10000000 k21820 [] = true := by decide +kernel
theorem g21820 : Good DD k21820 :=
  checkCut_sound T dOK 10000000 k21820 [] c21820 ag_nil
def c21498 : checkCut DD T 10000000 k21498 [k21820, k22107] = true := by decide +kernel
theorem g21498 : Good DD k21498 :=
  checkCut_sound T dOK 10000000 k21498 [k21820, k22107] c21498 (ag_cons g21820 (ag_cons g22107 ag_nil))
def c20725 : checkCut DD T 10000000 k20725 [] = true := by decide +kernel
theorem g20725 : Good DD k20725 :=
  checkCut_sound T dOK 10000000 k20725 [] c20725 ag_nil
def c20061 : checkCut DD T 10000000 k20061 [] = true := by decide +kernel
theorem g20061 : Good DD k20061 :=
  checkCut_sound T dOK 10000000 k20061 [] c20061 ag_nil
def c20059 : checkCut DD T 10000000 k20059 [k20061, k20725, k21498, k22739, k35881] = true := by decide +kernel
theorem g20059 : Good DD k20059 :=
  checkCut_sound T dOK 10000000 k20059 [k20061, k20725, k21498, k22739, k35881] c20059 (ag_cons g20061 (ag_cons g20725 (ag_cons g21498 (ag_cons g22739 (ag_cons g35881 ag_nil)))))
def c20057 : checkCut DD T 10000000 k20057 [k20059, k37521, k38628, k40825, k41529] = true := by decide +kernel
theorem g20057 : Good DD k20057 :=
  checkCut_sound T dOK 10000000 k20057 [k20059, k37521, k38628, k40825, k41529] c20057 (ag_cons g20059 (ag_cons g37521 (ag_cons g38628 (ag_cons g40825 (ag_cons g41529 ag_nil)))))
def c19465 : checkCut DD T 10000000 k19465 [] = true := by decide +kernel
theorem g19465 : Good DD k19465 :=
  checkCut_sound T dOK 10000000 k19465 [] c19465 ag_nil
def c19082 : checkCut DD T 10000000 k19082 [k19465] = true := by decide +kernel
theorem g19082 : Good DD k19082 :=
  checkCut_sound T dOK 10000000 k19082 [k19465] c19082 (ag_cons g19465 ag_nil)
def c18386 : checkCut DD T 10000000 k18386 [] = true := by decide +kernel
theorem g18386 : Good DD k18386 :=
  checkCut_sound T dOK 10000000 k18386 [] c18386 ag_nil
def c18133 : checkCut DD T 10000000 k18133 [] = true := by decide +kernel
theorem g18133 : Good DD k18133 :=
  checkCut_sound T dOK 10000000 k18133 [] c18133 ag_nil
def c17508 : checkCut DD T 10000000 k17508 [] = true := by decide +kernel
theorem g17508 : Good DD k17508 :=
  checkCut_sound T dOK 10000000 k17508 [] c17508 ag_nil
def c17208 : checkCut DD T 10000000 k17208 [k17508] = true := by decide +kernel
theorem g17208 : Good DD k17208 :=
  checkCut_sound T dOK 10000000 k17208 [k17508] c17208 (ag_cons g17508 ag_nil)
def c15688 : checkCut DD T 10000000 k15688 [] = true := by decide +kernel
theorem g15688 : Good DD k15688 :=
  checkCut_sound T dOK 10000000 k15688 [] c15688 ag_nil
def c15341 : checkCut DD T 10000000 k15341 [k15688] = true := by decide +kernel
theorem g15341 : Good DD k15341 :=
  checkCut_sound T dOK 10000000 k15341 [k15688] c15341 (ag_cons g15688 ag_nil)
def c14015 : checkCut DD T 10000000 k14015 [] = true := by decide +kernel
theorem g14015 : Good DD k14015 :=
  checkCut_sound T dOK 10000000 k14015 [] c14015 ag_nil
def c14011 : checkCut DD T 10000000 k14011 [k14015] = true := by decide +kernel
theorem g14011 : Good DD k14011 :=
  checkCut_sound T dOK 10000000 k14011 [k14015] c14011 (ag_cons g14015 ag_nil)
def c12963 : checkCut DD T 10000000 k12963 [] = true := by decide +kernel
theorem g12963 : Good DD k12963 :=
  checkCut_sound T dOK 10000000 k12963 [] c12963 ag_nil
def c12873 : checkCut DD T 10000000 k12873 [k12963] = true := by decide +kernel
theorem g12873 : Good DD k12873 :=
  checkCut_sound T dOK 10000000 k12873 [k12963] c12873 (ag_cons g12963 ag_nil)
def c12450 : checkCut DD T 10000000 k12450 [] = true := by decide +kernel
theorem g12450 : Good DD k12450 :=
  checkCut_sound T dOK 10000000 k12450 [] c12450 ag_nil
def c12449 : checkCut DD T 10000000 k12449 [k12450, k12873, k14011, k15341] = true := by decide +kernel
theorem g12449 : Good DD k12449 :=
  checkCut_sound T dOK 10000000 k12449 [k12450, k12873, k14011, k15341] c12449 (ag_cons g12450 (ag_cons g12873 (ag_cons g14011 (ag_cons g15341 ag_nil))))
def c11861 : checkCut DD T 10000000 k11861 [] = true := by decide +kernel
theorem g11861 : Good DD k11861 :=
  checkCut_sound T dOK 10000000 k11861 [] c11861 ag_nil
def c11860 : checkCut DD T 10000000 k11860 [k11861, k12449, k17208] = true := by decide +kernel
theorem g11860 : Good DD k11860 :=
  checkCut_sound T dOK 10000000 k11860 [k11861, k12449, k17208] c11860 (ag_cons g11861 (ag_cons g12449 (ag_cons g17208 ag_nil)))
def c11504 : checkCut DD T 10000000 k11504 [] = true := by decide +kernel
theorem g11504 : Good DD k11504 :=
  checkCut_sound T dOK 10000000 k11504 [] c11504 ag_nil
def c11181 : checkCut DD T 10000000 k11181 [k11504, k11860] = true := by decide +kernel
theorem g11181 : Good DD k11181 :=
  checkCut_sound T dOK 10000000 k11181 [k11504, k11860] c11181 (ag_cons g11504 (ag_cons g11860 ag_nil))
def c10806 : checkCut DD T 10000000 k10806 [] = true := by decide +kernel
theorem g10806 : Good DD k10806 :=
  checkCut_sound T dOK 10000000 k10806 [] c10806 ag_nil
def c10099 : checkCut DD T 10000000 k10099 [] = true := by decide +kernel
theorem g10099 : Good DD k10099 :=
  checkCut_sound T dOK 10000000 k10099 [] c10099 ag_nil
def c8655 : checkCut DD T 10000000 k8655 [] = true := by decide +kernel
theorem g8655 : Good DD k8655 :=
  checkCut_sound T dOK 10000000 k8655 [] c8655 ag_nil
def c8653 : checkCut DD T 10000000 k8653 [k8655, k10099] = true := by decide +kernel
theorem g8653 : Good DD k8653 :=
  checkCut_sound T dOK 10000000 k8653 [k8655, k10099] c8653 (ag_cons g8655 (ag_cons g10099 ag_nil))
def c8411 : checkCut DD T 10000000 k8411 [k8653] = true := by decide +kernel
theorem g8411 : Good DD k8411 :=
  checkCut_sound T dOK 10000000 k8411 [k8653] c8411 (ag_cons g8653 ag_nil)
def c8230 : checkCut DD T 10000000 k8230 [k8411, k10806, k11181, k18133, k18386, k19082] = true := by decide +kernel
theorem g8230 : Good DD k8230 :=
  checkCut_sound T dOK 10000000 k8230 [k8411, k10806, k11181, k18133, k18386, k19082] c8230 (ag_cons g8411 (ag_cons g10806 (ag_cons g11181 (ag_cons g18133 (ag_cons g18386 (ag_cons g19082 ag_nil))))))
def c7738 : checkCut DD T 10000000 k7738 [] = true := by decide +kernel
theorem g7738 : Good DD k7738 :=
  checkCut_sound T dOK 10000000 k7738 [] c7738 ag_nil
def c6891 : checkCut DD T 10000000 k6891 [] = true := by decide +kernel
theorem g6891 : Good DD k6891 :=
  checkCut_sound T dOK 10000000 k6891 [] c6891 ag_nil
def c6693 : checkCut DD T 10000000 k6693 [] = true := by decide +kernel
theorem g6693 : Good DD k6693 :=
  checkCut_sound T dOK 10000000 k6693 [] c6693 ag_nil
def c6609 : checkCut DD T 10000000 k6609 [] = true := by decide +kernel
theorem g6609 : Good DD k6609 :=
  checkCut_sound T dOK 10000000 k6609 [] c6609 ag_nil
def c6283 : checkCut DD T 10000000 k6283 [] = true := by decide +kernel
theorem g6283 : Good DD k6283 :=
  checkCut_sound T dOK 10000000 k6283 [] c6283 ag_nil
def c5438 : checkCut DD T 10000000 k5438 [] = true := by decide +kernel
theorem g5438 : Good DD k5438 :=
  checkCut_sound T dOK 10000000 k5438 [] c5438 ag_nil
def c5278 : checkCut DD T 10000000 k5278 [k5438] = true := by decide +kernel
theorem g5278 : Good DD k5278 :=
  checkCut_sound T dOK 10000000 k5278 [k5438] c5278 (ag_cons g5438 ag_nil)
def c4852 : checkCut DD T 10000000 k4852 [] = true := by decide +kernel
theorem g4852 : Good DD k4852 :=
  checkCut_sound T dOK 10000000 k4852 [] c4852 ag_nil
def c4420 : checkCut DD T 10000000 k4420 [] = true := by decide +kernel
theorem g4420 : Good DD k4420 :=
  checkCut_sound T dOK 10000000 k4420 [] c4420 ag_nil
def c4194 : checkCut DD T 10000000 k4194 [] = true := by decide +kernel
theorem g4194 : Good DD k4194 :=
  checkCut_sound T dOK 10000000 k4194 [] c4194 ag_nil
def c3545 : checkCut DD T 10000000 k3545 [] = true := by decide +kernel
theorem g3545 : Good DD k3545 :=
  checkCut_sound T dOK 10000000 k3545 [] c3545 ag_nil
def c3383 : checkCut DD T 10000000 k3383 [k3545] = true := by decide +kernel
theorem g3383 : Good DD k3383 :=
  checkCut_sound T dOK 10000000 k3383 [k3545] c3383 (ag_cons g3545 ag_nil)
def c3118 : checkCut DD T 10000000 k3118 [] = true := by decide +kernel
theorem g3118 : Good DD k3118 :=
  checkCut_sound T dOK 10000000 k3118 [] c3118 ag_nil
def c3117 : checkCut DD T 10000000 k3117 [k3118, k3383, k4194, k4420, k4852, k5278, k6283, k6609, k6693] = true := by decide +kernel
theorem g3117 : Good DD k3117 :=
  checkCut_sound T dOK 10000000 k3117 [k3118, k3383, k4194, k4420, k4852, k5278, k6283, k6609, k6693] c3117 (ag_cons g3118 (ag_cons g3383 (ag_cons g4194 (ag_cons g4420 (ag_cons g4852 (ag_cons g5278 (ag_cons g6283 (ag_cons g6609 (ag_cons g6693 ag_nil)))))))))
def c2356 : checkCut DD T 10000000 k2356 [] = true := by decide +kernel
theorem g2356 : Good DD k2356 :=
  checkCut_sound T dOK 10000000 k2356 [] c2356 ag_nil
def c2355 : checkCut DD T 10000000 k2355 [k2356, k3117] = true := by decide +kernel
theorem g2355 : Good DD k2355 :=
  checkCut_sound T dOK 10000000 k2355 [k2356, k3117] c2355 (ag_cons g2356 (ag_cons g3117 ag_nil))
def c1185 : checkCut DD T 10000000 k1185 [] = true := by decide +kernel
theorem g1185 : Good DD k1185 :=
  checkCut_sound T dOK 10000000 k1185 [] c1185 ag_nil
def c1181 : checkCut DD T 10000000 k1181 [k1185, k2355, k6891] = true := by decide +kernel
theorem g1181 : Good DD k1181 :=
  checkCut_sound T dOK 10000000 k1181 [k1185, k2355, k6891] c1181 (ag_cons g1185 (ag_cons g2355 (ag_cons g6891 ag_nil)))
def c1180 : checkCut DD T 10000000 k1180 [k1181, k7738, k8230, k20057, k41704] = true := by decide +kernel
theorem g1180 : Good DD k1180 :=
  checkCut_sound T dOK 10000000 k1180 [k1181, k7738, k8230, k20057, k41704] c1180 (ag_cons g1181 (ag_cons g7738 (ag_cons g8230 (ag_cons g20057 (ag_cons g41704 ag_nil)))))
def c10 : checkCut DD T 10000000 k10 [] = true := by decide +kernel
theorem g10 : Good DD k10 :=
  checkCut_sound T dOK 10000000 k10 [] c10 ag_nil
def c0 : checkCut DD T 10000000 k0 [k10, k1180, k42191, k63313] = true := by decide +kernel
theorem g0 : Good DD k0 :=
  checkCut_sound T dOK 10000000 k0 [k10, k1180, k42191, k63313] c0 (ag_cons g10 (ag_cons g1180 (ag_cons g42191 (ag_cons g63313 ag_nil))))

end C13

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, fun n h hiff he h8 h262 _ hp h23 h31 e47 e53 _ => ?_⟩
  have hin : ∀ x ∈ C13.DD.inn, x ∣ n := by
    intro x hx
    simp only [C13.DD, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact h23 | exact e53 | exact hp _ (by decide)
  have hpr : ∀ x ∈ C13.DD.inn, x.Prime := by
    intro x hx
    simp only [C13.DD, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hout : ∀ x ∈ C13.DD.out, ¬ x ∣ n := by
    intro x hx
    simp only [C13.DD, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      first | exact h31 | exact e47
  obtain ⟨P, hc⟩ := C13.ctx_of_H2 C13.DD h hiff he h8 h262 hin hpr hout C13.iOK
  exact (C13.g0 P hc _ (C13.inv_root hc)).elim
