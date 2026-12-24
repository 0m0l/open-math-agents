import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1

/-! Proof of R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1.H1 (exact maximum 158, second-largest element in 143..151).

Reuse: the generic rank/envelope/free-mask machinery in `OMA.SumDistinct9` is adapted from
upstream PR #75236 and the merged sibling proof for maximum 157 (second-largest 156), which in
turn adapted the bounds machinery from `Erdos1.erdos_1.variants.least_N_9.R1.H2.R1`. All credit
for that shared infrastructure goes to its authors.

New here: `bellGap`, `bound_on_subset_gap`, `second_largest_of_bell`, and `slice_gap`, which
use the exact window width `b` and gap `N - b` at the top envelope step to tighten all subset
lower bounds for `b < N`; minimal top-down certified stage tables `St0` for this slice; and
kernel-checked search certificates closing every candidate with `b` in `143..151`. -/

namespace OMA.SumDistinct9

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))

def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega

def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega

def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ certified st r (9-r) (cut r) N)
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr8 : r ≤ 8 := h8
  have hm : cut r ≤ 512 := hcut r hr hr8
  obtain ⟨t,ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 9-r := by rw [card_sdiff_of_subset hB,hc]
  let w := B.max' hne
  have hwM := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left r w N rfl h8
    (fun x hx => le_max' B x hx) hwM
    (fun _ hx => (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU,hc]) t N
    (by rw [hU]; exact window h _ _)
  rw [hU,hp,ht] at hh
  have hwidth := window h t w
  rw [ht] at hwidth
  have hb := (hcert r hr hr8).trans (certified_le st _ _ _ _ (by omega) (hv r hr hr8))
  change bound r ≤ w
  omega

/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8

theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem st_start {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) (hN : N ∈ A) :
    St A 8 N (fcommon F0 (Nat.pow 2 N)) := by
  refine ⟨A.erase N,{N},?_,erase_subset _ _,singleton_subset_iff.mpr hN,?_,?_,?_⟩
  · rw [card_erase_of_mem hN,c.2.1]
  · simp
  · exact free_insert free_empty (notMem_empty _)
  · intro x hx
    exact lt_of_le_of_ne (mem_Icc.mp (c.1.1 (mem_of_mem_erase hx))).2 (mem_erase.mp hx).1

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
theorem k7_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7 l1 l2 l3 l4 l5 l6 l7) :=
  level_mono (k6_mono l1 l2 l3 l4 l5 l6) l7

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)
theorem k6_complete : Complete A 6 (k6 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5_complete c) (k5_mono _ _ _ _ _)
theorem k7_complete : Complete A 7 (k7 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))
    (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6_complete c) (k6_mono _ _ _ _ _ _)

end

/-- `Cov A j F lo hi`: no next element `a` in `[lo,hi)` continues the search state. -/
def Cov (A : Finset ℕ) (j F lo hi : ℕ) : Prop :=
  ∀ a, lo ≤ a → a < hi → F.testBit (1450+a) = true → St A j a (fcommon F (Nat.pow 2 a)) → False

theorem cj {A : Finset ℕ} {j F l m h : ℕ} (x : Cov A j F l m) (y : Cov A j F m h) : Cov A j F l h :=
  fun a h1 h2 => (Nat.lt_or_ge a m).elim (x a h1) fun g => y a g h2

theorem cp {A : Finset ℕ} {j F p : ℕ} (h : St A j p (fcommon F (Nat.pow 2 p)) → False) :
    Cov A j F p (p+1) :=
  fun a h1 h2 _ hst => h (by obtain rfl : a = p := (by omega); exact hst)

theorem nd {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (x : Cov A j F (bd (j+1)) hi) (hj : j+1 ≤ 8 := by decide) : St A (j+1) hi F → False :=
  fun h => let ⟨a, h1, h2, hf, hst⟩ := st_step c hj h; x a h1 h2 hf hst

/-- One top-step envelope transition peeling off N above an 8-element set bounded by b < N,
using window width b and the gap (N - b) on the shifted copy. -/
def bellGap (n gap m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let lo := expand n i - i
    let other := max ((i - j) - gap) (expand n j - j)
    if lo + other ≤ b then minFrom (fun d => f i d + f j (b - d)) lo (b - other + 1 - lo)
    else 512) (m - 2^n) (m / 2 + 1 - (m - 2^n))

theorem bellGap_mono (n gap m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ i d, f i d ≤ g i d) :
    bellGap n gap m b f ≤ bellGap n gap m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def verifiedLayers7 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : Bool :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) (8 - r)

theorem verifiedLayers7_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 - r → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers7 st r = true := every_intro h

theorem certified_le7 (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8 - r)
    (h : verifiedLayers7 st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ (8 - r) = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Tighter lower bound on max(B) for B ⊆ A.erase N (|B| ≤ 7) when all elements of A.erase N
are at most b < N, using window width b and gap N - b at the top step. -/
theorem bound_on_subset_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N b : ℕ}
    (hbN : b < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers7 st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → bound r ≤ bellGap 8 (N - b) (cut r) b (certified st r (8 - r)))
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hN : N ∈ A) (hle : ∀ y ∈ A.erase N, y ≤ b)
    (hB : B ⊆ A.erase N) (hne : B.Nonempty) (h7 : B.card ≤ 7) :
    bound B.card ≤ B.max' hne := by
  let U := A.erase N
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr7 : r ≤ 7 := h7
  have hUA : U ⊆ A := erase_subset N A
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hN, hc]
  have hNU : N ∉ U := notMem_erase N A
  have hUins : insert N U = A := insert_erase hN
  have hUsd : Erdos1.IsSumDistinctSet U b := by
    refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hUA hx))).1, hle x hx⟩, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    exact congrArg (Subtype.val : A.powerset → Finset ℕ) (@h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hUA)⟩
      ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hUA)⟩ heq)
  have hm : cut r ≤ 512 := hcut r hr hr7
  obtain ⟨t, ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P' := U \ B
  have hdis : Disjoint P' B := disjoint_sdiff_self_left
  have hPB : P' ∪ B = U := sdiff_union_of_subset hB
  have hp : P'.card = 8 - r := by rw [card_sdiff_of_subset hB, hUcard]
  let w := B.max' hne
  have hwb : w ≤ b := hle _ (hB (max'_mem B hne))
  let i := rank U t
  let j := rank U (t - N)
  have ht_eq : cut r = i + j := by
    rw [← ht, ← hUins, rank_insert hNU t]
  have hji : j ≤ i := rank_mono U (by omega)
  have hi_le : i ≤ 2 ^ 8 := by simpa [hUcard] using rank_le U t
  have hwinA := window h t b
  rw [ht, ← hUins, rank_insert hNU (t + b)] at hwinA
  change rank U (t + b) + rank U (t + b - N) ≤ cut r + b at hwinA
  have g0 : i ≤ rank U (t + b) := rank_mono U (by omega)
  have g1 : j ≤ rank U (t + b - N) := rank_mono U (by omega)
  have h0 := growth U b hle (by omega) t
  have h1 := growth U b hle (by omega) (t - N)
  rw [hUcard] at h0 h1
  have eqShift : t - (N : ℤ) + (b : ℤ) = t + (b : ℤ) - (N : ℤ) := by ring
  rw [eqShift] at h1
  have hgap := window hUsd (t + b - N) (N - b)
  have eqGap : (t + (b : ℤ) - (N : ℤ)) + ((N - b : ℕ) : ℤ) = t := by omega
  rw [eqGap] at hgap
  let d := rank U (t + b) - i
  let d' := rank U (t + b - N) - j
  let L := expand 8 i - i
  let K := max ((i - j) - (N - b)) (expand 8 j - j)
  have hdlo : L ≤ d := by dsimp [L, d]; change expand 8 i ≤ rank U (t + b) at h0; omega
  have hd'lo : K ≤ d' := by
    dsimp [K, d']
    change expand 8 j ≤ rank U (t + b - N) at h1
    change i ≤ rank U (t + b - N) + (N - b) at hgap
    omega
  have hdd' : d + d' ≤ b := by dsimp [d, d']; omega
  have e0 := envelope_sound P' B hdis r w b rfl (by omega)
    (fun x hx => le_max' B x hx) hwb (fun x hx => hle x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) t d (by rw [hPB]; change rank U (t + b) ≤ i + d; dsimp [d]; omega)
  have e1 := envelope_sound P' B hdis r w b rfl (by omega)
    (fun x hx => le_max' B x hx) hwb (fun x hx => hle x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) (t - N) (b - d) (by
      rw [hPB, eqShift]; change rank U (t + b - N) ≤ j + (b - d); dsimp [d, d'] at *; omega)
  rw [hPB, hp] at e0 e1
  have eqShiftW : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [eqShiftW] at e1
  have hwinW := window h t w
  rw [ht, ← hUins, rank_insert hNU (t + w)] at hwinW
  have hsum_env : envelope r (8 - r) i d + envelope r (8 - r) j (b - d) ≤ w := by
    change envelope r (8 - r) i d + i ≤ rank U (t + w) at e0
    change envelope r (8 - r) j (b - d) + j ≤ rank U (t + w - N) at e1
    change rank U (t + w) + rank U (t + w - N) ≤ cut r + w at hwinW
    omega
  have hbell_le : bellGap 8 (N - b) (cut r) b (envelope r (8 - r)) ≤ w := by
    unfold bellGap
    refine Nat.le_trans (minFrom_le _ _ _ j (by omega) (by omega)) ?_
    dsimp only
    have hsub : cut r - j = i := by omega
    rw [hsub]
    change (if L + K ≤ b then minFrom _ L (b - K + 1 - L) else 512) ≤ w
    rw [if_pos (by omega)]
    exact Nat.le_trans (minFrom_le _ _ _ d hdlo (by omega)) hsum_env
  have hcert_r := hcert r hr hr7
  have hmono := bellGap_mono 8 (N - b) (cut r) b (fun ii dd => certified_le7 st r (8 - r) ii dd le_rfl (hv r hr hr7))
  exact (hcert_r.trans hmono).trans hbell_le

/-- Certified lower bound on the second-largest element of any 9-element sum-distinct set
with exact maximum N ≤ 160, using a single bell step (no stage table needed for r = 8). -/
theorem second_largest_of_bell {N lo8 cut8 : ℕ} (hcut8 : cut8 ≤ 512)
    (hbell8 : lo8 ≤ bell 8 cut8 N (fun i _ => expand 8 i - i))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hcard : A.card = 9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ b, lo8 ≤ b ∧ b < N ∧ b ∈ A ∧ ∀ y ∈ A.erase N, y ≤ b := by
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  let U := A.erase N
  have hc8 : U.card = 8 := by rw [card_erase_of_mem hN, hcard]
  have hne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := exists_rank hsd (m := cut8) (by rw [hcard]; exact hcut8)
  let w := U.max' hne
  have hwm : w ∈ U := max'_mem U hne
  have hwA : w ∈ A := mem_of_mem_erase hwm
  have hw_lt : w < N := lt_of_le_of_ne (mem_Icc.mp (hA hwA)).2 (mem_erase.mp hwm).1
  have hP : ({N} : Finset ℕ) ∪ U = A := by rw [singleton_union, insert_erase hN]
  have hdis : Disjoint ({N} : Finset ℕ) U := disjoint_singleton_left.mpr (notMem_erase N A)
  have hh := envelope_sound {N} U hdis 8 w N hc8 le_rfl
    (fun x hx => le_max' U x hx) (le_of_lt hw_lt)
    (fun x hx => by rw [mem_singleton.mp hx]) (by rw [hP, hcard]) t N
    (by rw [hP]; exact window hsd t N)
  rw [hP, card_singleton, ht] at hh
  have hwinW := window hsd t w
  rw [ht] at hwinW
  have hlo : lo8 ≤ w := by
    have heq : envelope 8 1 cut8 N = bell 8 cut8 N (fun i _ => expand 8 i - i) := rfl
    rw [heq] at hh
    omega
  exact ⟨w, hlo, hw_lt, hwA, fun y hy => le_max' U y hy⟩

/-- Directly turn a fixed-b slice refutation into a collision, using gap-certified bounds sb. -/
theorem slice_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut sb : ℕ → ℕ} {N b : ℕ}
    (hN160 : N ≤ 160) (hbN : b < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers7 st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → sb r ≤ bellGap 8 (N - b) (cut r) b (certified st r (8 - r)))
    (hsbN : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ N)
    (hsb8 : sb 8 ≤ b)
    (hrej : ∀ A : Finset ℕ, Ctx A N sb →
      ¬ St A 7 b (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)))
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hN : N ∈ A) (hbA : b ∈ A)
    (hle : ∀ y ∈ A.erase N, y ≤ b) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    by_cases hNB : N ∈ B
    · exact (hsbN B.card (card_pos.mpr hne) hB8).trans (le_max' B N hNB)
    · have hBU : B ⊆ A.erase N := fun x hx =>
        mem_erase.mpr ⟨fun e => hNB (e ▸ hx), hB hx⟩
      by_cases h7 : B.card ≤ 7
      · exact bound_on_subset_gap hbN hcut hv hcert hsd hcard hN hle hBU hne h7
      · have hB8eq : B.card = 8 := by omega
        have hUcard : (A.erase N).card = 8 := by rw [card_erase_of_mem hN, hcard]
        have hBeq : B = A.erase N := eq_of_subset_of_card_le hBU (by omega)
        have hbB : b ∈ B := by rw [hBeq]; exact mem_erase.mpr ⟨by omega, hbA⟩
        rw [hB8eq]
        exact hsb8.trans (le_max' B b hbB)
  have c : Ctx A N sb := ⟨hsd, hcard, hN160, hbound⟩
  have hb_er : b ∈ A.erase N := mem_erase.mpr ⟨by omega, hbA⟩
  have hbN_ne : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hst : St A 7 b (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) := by
    refine ⟨(A.erase N).erase b, insert b {N}, ?_,
      (erase_subset _ _).trans (erase_subset _ _),
      insert_subset_iff.mpr ⟨hbA, singleton_subset_iff.mpr hN⟩, ?_,
      free_insert (free_insert free_empty (notMem_empty _)) hbN_ne, ?_⟩
    · rw [card_erase_of_mem hb_er, card_erase_of_mem hN, hcard]
    · refine disjoint_left.mpr fun x hx hp => ?_
      rcases mem_insert.mp hp with e | hp
      · exact (mem_erase.mp hx).1 e
      · exact (mem_erase.mp (mem_of_mem_erase hx)).1 (mem_singleton.mp hp)
    · intro x hx
      have hne_b : x ≠ b := (mem_erase.mp hx).1
      have hx_le := hle x (mem_of_mem_erase hx)
      omega
  exact hrej A c hst

namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 2,1 => (1,8,74,0x10101010401000000808080808140802020202020202070300000000000000c040c0001010101010106040080808080808081c12020202020202020803)
  | 2,2 => (1,16,82,0x10101010401000000000000808080c0800000000000002020203000000000000000000000000000000101010404040000000000808080810140000000000020203030600000000000000c1008180000000101010104050700000080808080810181e020202020202020509060000000000000000c041c00000101010101010607000080808080808081c1802020202020202020804)
  | 2,3 => (1,32,82,0x1010100000000000000008040800000000000000020103000000000000000000000000000000000000101050000000000000081408140000000000000203020600000000000000010041c000000000001010403080000000080808081814200000000000020306030900000000000000c1008280000000000010406030a000000000000808100c2c0000000000020202030b0000000000000182408280000000000010407030b000000000000808140c300000000002030303040c000000000000c08100c340000000000010405030d0000000000808141810300000000000020306030d000000000000c0c180c340001010101040406070c8080808081010101c242a0002000102020205090b0000000000000000c042c0000000001010101040a00000000408080808142000000202020202020605)
  | 2,4 => (1,58,97,0x2010600000000000000000002008380000000000000000041408200000000000000000040a041200000000000000000203020a000000000000000002040105000000000000000001020082c0000000000000000040c041800000000000000000203020d000000000000000001840106800000000000000000418083800000000000000000004021e00000000000000000102020f00000000000000000000000000000000000000000041c0840000000000000020a141c081e0000000000000203080c04100000000000000001838501888000000000000000c10200c480000000000000002080c062400000000000000000307021300000000000000000003808a00000000000000000142408500000000000000000040c042a00000000000000020609031500000000000002038406020a0000000000004101420301454000000000004040a0a120a2c0000000002030303070c061600000000000081020385028b800000000000410101c20145c0000000004040a0c14180c2c00000000000003050809041700000000000001028284020b8000000000000081818181058000000000608080e18200c2800000000000202050a0e051500000000000000000304810b0000000000000000c1c280c5800000000000000040610062e00000000000000020306031700000000000001820202020b0000000000000000c080c0c5c0000000000000000040c042e00000000000000020307031600000000000081020384028a0000000000000000c14200c5400000000000004080a10082a00000000000202050508051400000000018181830304030940404040c1010181818242c3c0002000004040608080e12200000000000000002020403100000000000000000000180878000000000000000004040834000000000000000002040414000000000202020202020606)
  | 2,5 => (8,89,90,0xb011e00000000000001424380c7800000000000105090c041f000000000080c1c282c147c0000000306080b1014061e0000000000c14204050147c000000000104060d11052000000000000001c2c3c0c840000000000070b0f14042100000000000002030440c8800000000000005090e032300000000000001428380c8c00000000000000050a022400000000000001420340c90000000000005080e14042300000000000001420400c9000000000000000050c0225000000000000000143808940000000000000000060126000000000000000001804980000000000000007080225000000000000000001804980000000000000000070126000000000000014284c0c9400000000060d151a1e0523000000000102448607014900000000000060e1317042500000000000002c384c0c98000000000008080d16042600000000000002020380c9c00000000000000080a0228000000000000000342808a000000000000000000e0129000000000000000001804a40000000000000007080228000000000000000002004a40000000000000000000000000000000000000003404a80000000000000000000000000000000000000000404ac00000000000000050b022a000000000000000042008ac00000000000000060a022b000000000001424344010a800000207080c0f10140728000000008202c34405018a40000000205090a0d11062a000000008182428385018a8000000000407080c11052b000000000101828283814ac0000020308080b0f14072a00000080c18181828381cac000003040404080d0d072b00000080c1c1c2834381ca8020306070a0c0d10140928000080c18181c28384020a40000020306070a0d0d0729000080c18181c282c3420a00203060606070a0c0c092680c18181c2834405464288c00020306080b0d1017082400000080c18182028401c94000000040406080d0d062500000000000080c181810980000000000000006070226000000000000c18182410940000000000000000020126000000000000000080c089800000000000000000601250000000000000000c14088c00000000000000000301240000000000000000404089000000000000000000000000000000000000000000000000000000000003060a031e0000000000000001828087c000000000000000709021f0000000000008181424107800000200000307070a071c0000000000814141418146c000000000000030203031d)
  | 2,6 => (45,133,84,0x191e02480000000000011151a03490000000001014181b0449000000d1213171a1b0648a0d1316181b1f2428094600d101315181c242808475080b1114151921250948000080d1013161a220749000000e1112162028064900000000e10131e25054a0000000000f101a1e044b0000000000e111b1f044b000000000040c181c044c00000000003070e1e044c00000010915191f24064b000000000030c1b1f044c0000000000713171d044d0000000000000191d024d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f24024900000001f22263337054600000001d2222263505470000000001d2226260448000000000002222240349000000000001f2426034900000000000001d1f024a0000000000000001d014b0000000000000001d014b0000000000000000000000000000000000000000000000000000000001f014b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040149000000000060a161e044600000000003111a1d0447000000000000408190348000000000000f161a03480000000000002161a034900000000000080c0f03490000000010a0d0e1d0548000000000060a0f0f0449000000003070b0c1205490000007080b0f10150648004090a0e1215181c08460000405080d0d1014074800000000205070a0b054a00000000000020306034d)
  | 3,1 => (1,16,98,0x10101030100000000000000404080810080000000000000102030304030000000000000080c0c0c10100000000000040404040405040000000080810101010141c1400000003030303030305070600000000000000000101808180001010101010101010509074040404040408080808182c1c0000000303030303060607060000000000c0c0c0c0c0c181c000000030304040404040707000000c10101010101010201b030303030303030303030b04)
  | 3,2 => (1,32,121,0x404040000000000000000000000020404040000000000000000000000030302030000000000000000000001018181820000000000000000000001010100c140000000000000000080608080a0a0a00000000000000000000030306030600000000000000000000000003008380000000000000000000404041410200000000000000000000404041008100000000000000000000003030703090000000000000000000001820201850000000000000000000001014240c2800000000000000000000040a0c061600000000000000000000060609030b00000000000000018303030505030500000000000000004101c1c1c1c182c0000000000000000040c0e0e100a1800000000000002030306060809070c000000000000010181818183848386800000000000010101010101c241c3400000004040808080808081014141800000000030303030303030509090d0000000000000000000002020401868000004040000000404041414242c320000000002040404040c0c12121c1400000000000003020303030606070b00000000000000008181818181830580000000000000c0c0c101010101c28000000000006080808080808081010000003030303030303030303030b05)
  | 3,3 => (1,62,98,0x3010300000000000000000040c08100000000000000000020402050000000000000000810100c1800000000000000020306030600000000000000000001c041c000000000000000001070208000000000000000000818082400000000000000000103020a000000000000000001028082800000000000000000309020b000000000000000000018043000000000000000000006010d000000000000000001c30083400000000000000000709020e000000000000000001824083c0000000000000003090c030f0000000000000000c20240c400000000000000307090d04100000000000018282c383c143c000000000606090b0b0c061000000000000181828283414440000000001070607070d0612000000000181c1c20303c18480000000203060608090f07130000000080c0c0c1c24341c500000000403040407090f0714000000000080c1010102818540000000000020303090d0515000000000000018283048105000000000000105070b11051500000000000040818183014580000000000020303090f05160000000000000001020300c5c00000000000005050909041700000000008141818344818580000000000000307090c0417000000000000414182828145c00000000000307090f12051600000041018283c3c4c4c20500000000107090b0c101007150000000001818202434341858000000000407080a0a0a06160000000000c101828282c185c00000000010409090b0c06170000000181818282830341c5800000002060707070b0d0717000000018181c1c1c2c341c5c00020306060608080b0d09160080c0c1c1c202020303828500203040404070707090d0a15808100c101010101820302c570002020303030307070b0b14000000000101010202028184800010105050507090c0c090f00000000804080c141c241c4000000000000001030606041000000000000080c0c0c0c143c00000000000303040404050d00000000c1010101010101c28000303030302030303030908)
  | 3,4 => (10,101,97,0x480458000000000000181e242a082a0000000000090b0e0f12051600000000030485858609830b80000000010182428344c186000000000020a0e0e1a240c32000000000206080c0f1606190000000000030404878b028d000000000000c18243450146c000000000206080e12200c3800000000010204040b16061c00000000000001018508820e800000000000000001c400878000000000000020e1a26083c00000000000001060c10041f00000000000001848687820f80000000008202838587018780000000000040e122a360a3e0000000000000306101604200000000000000002068981908000000000000001448600c8400000000000000041a2a06440000000000000000021002230000000000000000018681118000000000000000000180490000000000000000000220248000000000000000e191e03230000000000000000070a0112000000000000000003444089400000000000000001a22044a0000000000000000100d0226000000000000000000888113000000000000000406c540c9400000000000000242436064c000000000000001011150326000000000002870a8c900292800000c40486474788488208c000000201a2c32363a3e0e480000000106131717191c0725000000000188098a8b8c831300000000440404c5454581c98000000000e1c2026282e0c4e0000000002090f111117062800000000840888890b0c8394000000000142840484c5c18a400000008141a222226320e5200040b0d0e0e1215191c0928000284058607070a0b0e04948000818202c30344c586824a800060e12141420282c38125400010407080b0e101117092b00008484858587080a0c04958181828282c344450587028a80c0e0e0e1416181e222e1456000207070a0b0c0c0c12092b00810303850505878a8c85154081818202c38506068802ca000040c0c1218262a323e12520000000406070d12141a072a00000000018486878a8e831500000000000182830486014ac00000000080c10141a260c5600000005060a0a0b101a072a00000000000000038608019580000000000001028345010ac00000000000c141a20200a540000030a0a0a0e10121a082800000000018505050809031480000000000001830404010a400000000061414141e200c50000000030a0a0b10191b072600000506880b0d0d8f8f8411800002828284c58606870209000000000042024282c320c4a000000000d0e1112161606250000000000000687888982130000000000000283040401098000000000614141816180c4a000000000000080a0a0c04260000000000000505050782130000000000004283034401494000000141414161a20200e46000000000a0a0a0b0c1006240000000001050505060803120000000282828282830401c8c00080814141414181e2012430607070a0b0c0c0c0f120b1e02020303840505048688050f8040c1418100010202c3c287c04060000000e0e12001e143c0000000000020000000a051e)
  | 3,5 => (50,156,122,0xa004fc0000000000000000000022252c033f0000000000000000000787c8ca811000000000000000000191c1d1f26054100000000000005c6464687894b01d04000000000000141718191a212807420000000000048505460648098ac210800000000131515161d23282b310941000000000404c505c748894acc4250800000000000011171b1f2529300743000000000000000545c748894b019100000000000001215191d20273107440000000000000004860687c98b41914000000000000001115191c232a06460000000000000384c58688094b01d18000000000000000014151b21280547000000000000034445060707c981d1c0000000000001015181a20273207460000000000000000000546c88b4111c00000000000000000000001722024800000000000000000000000708c09200000000000000000000000192002490000000000000000000000070940924000000000000000000151e262c044800000000000000000004c6c849c1124000000000000000000001e242803490000000000000000000748c9ca411200000000000001b2224282e363c074600000000000000000848ca4d4ec151c00000000000000001c1e263036054800000000000000000000000acc4092400000000000000000000002e3802490000000000000000000000000c4052800000000000000000000000028014b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f014b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038014b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc052c0000000000000000000031313103490000000000000bcc4c4f0f501041d180000000000000007313131333e064700000000000000000c4c4c4c4cc152000000000000000002f2f31313305490000000000000000010bcc4c4cc152400000000000000000009111331044a0000000000000000000183038bc112c000000000000000001080b0e14054b000000000000000000018203048113000000000000000000000070b11034c000000000000000000020385070112c0000000000000000000309111a044c00000000000000000000000284c093400000000000000000000000f16024d00000000000000000000000304c093800000000000000000000000d18024e000000000000000000008345068113400000000000000000000080f15034e00000000000000000000024404c0d38000000000000000000070e141a044d00000000000000c283c546470841d2c00000000000000050c13171a1f064c000000000000000082844546074193400000000000000080f12161a1d064d0000000000000000c2834486068193800000000000000060c10141a1e064e00000000000182838506c70707c2134000000000004070c12191a1c1d084e000000000001024405c60686c742138000000000000070e151718181b074f0000c2c48545860000000004c68312c000009101213000000000010170b4c00014304000000000000000447031330a00000000000000000611181e0e4b000000000000004304c647888941d24000000000d14191d2026282b300946000000000002c4860788c9ca0b4211c0000000000070e13191e22252b084800000000000244054646c808ca421200000000000060b0f0016002228084900000000000000000000000006405240000000000000000000000002001480000000000000000000000000000000000000000000000000000000220149)
  | 4,1 => (1,32,147,0x4040804000000000000000000000000000001010101000000000000000000000000000000303020300000000000000000000000000000060804080000000000000000000000000000010100814000000000000000000000000000282828182800000000000000000000000000050606030600000000000000000000000020a0c0c0e0a0e0000000000000000000000010141c1c1c142000000000000000000002828383038404038400000000000000000000405060606080907090000000000000000000020a0c0e0e0e120e1400000000000000000000418181c2020281c28000000000000000000000101030384848305800000000000000000000000407090a0a050b0000000000000000000000a10141414140c140000000000000000000000418242c2c2c182c000000000000000000008101038505858386000000000000000000003030306060a0c070c000000000000000000008080404080c160e1a000000000000000000008080c10101c301c34000000000000800000010202828506060586000000000000000000002040506060a0a070d00000000000000000060a0c0c0c0c0c16101a000000000000018181c1c1c1c1c1c2c2c28300000020202038303030383838385050507050000202020506060506050406060606060f0b00000000c0c0a0c0a080e080c0e0e0e0e1a160000c141818001c00181c1c1c1c1c1c1c3c2b0300000000000000010181830303030308840000000000000000000000404040404040605)
  | 4,2 => (1,59,130,0x80418000000000000000000000000020602060000000000000000000000004181c0c1c0000000000000000000000020608030800000000000000000000000081c200c240000000000000000000000020609030a000000000000000000000081c24281028000000000000000000000005080b030b0000000000000000000000010202c0c30000000000000000000000002070a030d000000000000000000000001c2c340c34000000000000000000000004080c030e0000000000000000000000000142c083c0000000000000000000000050d0e030f00000000000000000000008103038104000000000000000000005050a0e0e0510000000000000004041018283c3c3c203c00000000000000000001060b0c1005100000000000000000000000410283c1044000000000000000000000004080d03120000000000000000000000c1c2c441048000000000000000000000308090f04130000000000000000000000c182430105000000000000000000000070a0b130414000000000000000000000282c30441054000000000000000000060c0c0d13051500000000000001c1c303034445050205000000000000304070b0c0d0d121209150000000000000082c24303034383820580000000000000807080c0c0d0f1408160000000000000002c30302c343c401c5c000000000000050c0b070b0d1014081700000000004000000243034404c5428580000000000000000070b0c0f0f1106170000000000000000020242838404c185c0000000000000006080c0e0f1414071600000000000001c283c404050505020500000000000000005090b0e101010071500000000000000004101c344440441c5800000000000000000708101010120616000000000000000000004080c2048145c000000000000000000000003061203170000000000000000000000c343c4c10580000000000000000000000040d12031700000000000000000000000101c400c5c0000000000000000000404090c120516000000000000000101c202c4048481c5000000000000000030307090c0f100715000000000000000081014242830381c54000000000000000506060a0a0a0f07140000000001018181818182c2c3c3c284806050703050707070a0a0b0e0e0e0e0f010080000041814180c101c282828384200000000020000000303040606060f10000000000000000000004141c0c1c143c0000000000000001030007070707070d000000000000000000018000c1018142800000000000000000004040404030507)
  | 4,3 => (8,92,91,0x2402380000000000000384c6c0c7000000000000689098c820e800000000080d0f1315051e00000000a141e262a360c3c00000000020344c5464147c0000010304878a0a8e838f801050b0e12151b1d1e091e000020e181c262e3638103e00000001c2c404c5c601880000000000007098b0c8210800000000001216191f0421000000000001e2a2e36084400000000000004c586c0c8c0000000000088a8c0f8211800000000000012171b0324000000000000028343a06480000000004454648088148c0000000000088c0e0f0212000000000000015171d032500000000000222c343e084a00000000000004c5c6c0c9800000000000308098e8213000000005091115182206250000000020614222a3c0c4c0000000001c28587088149800000309090c8f11110392a041515181a1e2323230a230001c1c2828343e3e3e10480000000404054586c7c18940000000000080a0b0f8213000000000031012161f0526000000000001010243e084e000000000000418285410a000000000000103058b82140000000000000020817032900000000000000e121a06520000000000c2034447c14a000000000000205070f82148000000000004090d18042a000000000000e18283e0854000000000001834486010ac000000000386070a0b02958000003080b10131d25072a00000020c0e1c202c380e56000000010343c506c8418ac00000485880b8e8f92839570a1015191c1f2326260a280141e242c2e3a3e464812520183048484c6474788024aa060888898b0c8d0f10051500d0710121215171a1c092b00018161e22262e30301056000002038485050788c1ca80000000007898a8d0f829580000000c0f14161a1b062b000001620282c2e3e460e5400000005868707c889018a00000000000000c8e8f8194800000000000000191c02290000000000004303a42085000000004468707488881898000a0a0e8f0f11111104118000d0d13171a1e1e1e082400000001e262c3034340c4a00000000000405058581094000000000006088a8b8213000000000000d11130f0426000000000060e161e320a4a00000000000001420640c9800000000000080830c8213000000000000003031903250000000000000001e320446000000000000000006404900000000000000000008092000000000000000000a012300000000000000018220442000000000303c4c5060147800000000000688890b020f800000000000b0c1014041f0000000060a1a1c20240c3c0000004141c283438381c74000000000101830484828f80000000000000003030221)
  | 4,4 => (49,136,94,0x3a01480000000000000000c0d8092400000000000002c323403490000000094a4b8c4e9001920000001f24252a2c343a07490000000088989cc8e0f019240000026242e34383b430748949cacc4d0e0ed050d10291801b272d3233393d41420947004c5c74b4bcd0e4f0f8252001115161a1d3335383c094900004c5c6074ccd4e0f02124000000000002b1f3538044a000000000000000000d0052c0000000000000000030014b000000000000000000b00530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110052c0000000000000000040014c000000000000000000f005300000000000000383e44034b00000000d090ed0111101924021372839394045454509460074c08cd8d4f1050504251c00e0e1f321a37371f320948002828404058589c6cb825240000c0c0c1124182b1b08490000000000003434445c11280000000000000000013014b0000000000000000003c052c000000000000000000b014c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023014b0000000000000000007c0530000000000000000001b014c000000000000005c68c00d2c000000013171a1c32370649004c5c6870c8d4e4e8f8251801113161b203337383c094700343850587074c0a0d02520b0c1014171b1e24282a0a4800003438505c6c84aca42124000000013171d28292d0649000000546c8c94a8acc01d20000000f151e21262a2c0749000000006c748c8ca0a81924000000000191d1f0025054a)
  | 5,1 => (1,59,161,0xa020c0000000000000000000000000000000006060206000000000000000000000000000000000183810380000000000000000000000000000000814200c200000000000000000000000000000000610120612000000000000000000000000000002050909040a00000000000000000000000001830405050503050000000000000000000000000001018282c2c142c0000000000000000000000000000020c1618081800000000000000000000000000000004090b030d00000000000000000000000000000183058682068000000000000000000000000000004182c3810380000000000000000000000000000000a121a061e000000000000000000000000000002080d0f040f0000000000000000000000000000018385070208000000000000000000000000000101c283c3c1440000000000000000000000202101a1e1e1e1e101e000000000000000000000000050b0c10101006100000000000000000000000000003038708088288800000000000000000000000000040c30384414480000000000000000000000000020181e24240a240000000000000000000000000010060a10120513000000000000000000000000000808050689028a000000000000000000000000000401c3c484c145000000000000000000000000000201e241e260a2a0000000000000000000000000f090e101414061500000000000000000000030706880a0a0a0a040a000000000000000000000383030404c5454542054000000000000000000041816162022282a2a122c00000000000000010109090e1012121414160b1600000000000000000204048688088909090a850b80000000000000000102828344048444c4c58285c000000000000000a0a12181c202428282c2c162c000000000000000206050c0b1010141414140b17000000000000000003030585878789090a8a850b80000000000000000101c2440344044545454285800000000000000021616221a2024282828281628000000000000000000040b0c12111415151509150000000000000000000001060788898a8a8a840b0000000000000000000001c1c3440485050582058000000000000000000000000101a2224242a0c2e00000000000000000000000407090d0e121407170000000000000000000003828485068a0b0b040b0000000000000000000000814282c2c38504c205c000000000000000002020c0c141618161c26142e000000000000000001010a0b0a0a0b1014140a160000000000000000010383858588088a0a0a050a0000000000000000000040c20203034444444245400000000000000000000080a121818181824102a0000000000000000010906080c0d0d0d12120a140000000000000003048606868686868888888589000001028303030303030303030303c3c3c3c403c00001010101414141414141414141414141420200303080808080909090b0b0b0b0b0b0b0b0b12100181830305040404040404058585858585858907c04180c0c10101010102024282820282828284c3400000000000610100a04060e0e0e100e10101a140000050000020203030302050505050505021006)
  | 5,2 => (5,90,101,0x1b011d00000000000000000090e010f00000000000000345c7074107800000000000001a2c323a083e0000000000d1315191d1d061f0000508080b8d0e0f0f0f048f0000142c2c506068787c7c247c0000410101e282a343e3e12400000000020c1012181d1e072100000000006068a8d0d90831080000000000020405468801488000000000000a1a24303c0a4600000000000000d0d1c220423000000000000000040c900192000000000000001424647c1090000000000000c1a283a460a4600000000000000a101117042400000000000000205058f82128000000000000000146c880c94000000000000000001a44044c0000000000000000a172203260000000000000090e11110212800000000000003c64788810980000000000008143234440a4c00000000009121a1e2323062500004898a8d109191919184918000284040587c8090909024900000e1a1a283436444648124a0000000071115172022230726000000000088910101093031300000000000034546c7080149c0000000000014242e2e380a50000000000000012121820042800000000000000006899281948000000000000028383c9410a400000000000162c4a4a4c0a500000000000002131925200529000000000000003868b10021500000000000000002c448c0ca80000000000000000016420456000000000000000081c26032b00000000000000b90931382150000000000000050788c9010ac00000000000121e3c3e4e0a560000000000e171f242828062a000070c0d0f9212941414049400003c54546c808094949424a40001824243238404040401254000000f161a1c20212127082a0000000080b0e90109091039580000034606c748080889c20ac0262830323a3c42444c501454e0e1316181b1d1f2121230b2b60a8a8d0d0f0f0f8f91130595805454686878787884909c28aa22c2c36363e3e444a4e4e165000f0f17171c1c202022220a29686890a8b8d0e0f1010118594805454686878787878909028a00002c2c36363e3e484848124d016161b1b1f1f232323230b23005858a8a8d0e0f0f0f0f05120000004458586c6c7c7c7c2094000002c2c36363e3e3e40104a00000000017171c1d1e200626000000000010b8e0e0f9003130000000014146060747c841c940000000000010161a1c400a4c000000000030c0c0e0e10062600000000505078787888c8392801414282c2c4054548080288c004040e0e0e1620202a2a1448000020303080b0c101010092400000018183838385058784118000000008181c2c2c346c1c84002040c0e123030303838143c000000303051010151919081f00000000082038808080b038f80000000143434344444501c78000101010181820242a2e123830308090b0d0d1112120c0b1b000000304858606060685840e80000000042828302020201c7c0000000000010100e08080a420000000000000000303040324)
  | 5,3 => (45,135,94,0xfc05240000000000000003a440249000000000000d4fd1114112000000000000323c4142044900000000000000f0f5140d24000000000003d41454504480000d8e0f50909191918211802d3333393d3d434343094700a8c0c0dce8f0f8f8f82520000002a34383a3e3f3f074900000000d0d4e8f8fd18192400000000030383c3d41054a0000000000b4d4e8e8fc152c0000000000035353b3b044b00000000000000c0d8d80d30000000000002d313236044c0000000000b8b8ccf924152c00000000025252a392e054c000000000088889c9cac15340000000000000002346024d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000119180924000000000414646464605460000000000fd05050504151c0000000003d3e424242054800000000000000f505080d2400000000000304041440449000000000000b4f8fd0c1128000000000002828283e044b00000000000000909ca00d2c0000000000000222627034c000000000000009898a40d300000000002727292929054b00000000009494a8a8a815300000000002020252525054d0000000000000000808009340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020430249000000000101010111101518000000000382d3d41410547000000000074a0e0e0e0152000000000000353535390448000000000000c0c0c0d811240000000002b2b2b31310549000000a0a0a0b0b0c4e41d2000000000025292a2e3605490000000080a4a4b0c4c81924000002a2a2c2c2e323c0748a0a0b4b4b4bcd8d8f0ec291a3232829292e333338380a47008080949494a4b8b8cc2524000000000212126262a054b)
  | 6,1 => (5,92,109,0x6c0470000000000000000003638380638000000000000000181a1c1d041d00000000000000b0c0d0d8e828f0000000000545860687070781c78000000000002a3034383a3a0c3e0000000001919191b1d1e1e071f0000a8c8c8c8d8e8f0f0f0f050f0000004c5c6870787c7c7c7c247c000001e1e2e34383c40404012400000000001818181e1f202007210000000000c0c0d8f8f90908390800000000048485c647484881c880000000001c1c242c2e40440e4600000000000000e0e2021220523000000000000000000a8f110192000000000000000000788c8c0c9000000000000003e3e4646460a460000000000000001920242404240000000000000000c0e9212021280000000000000006c848894109400000000000000034384248084c00000000000001a1d1d212505260000000000d8e0e10911292839280000000000000747c848c8c149800000000000343a3e4248480c4c0000000001e1e1e2024242407250000d0f0f11919191919191851180000060707c848c909090902490000002828383e4246484848124a0000000001d1d1d1e20232307260000000000e8e8e8f109093039300000000005c5c70747878941c9c00000000026262e36383a460e50000000000000012131d1f270528000000000000000000d0e9001948000000000000000007878780ca40000000000000343c3c50500a500000000000000001c1f262604290000000000000000e8f101202150000000000000000788094a010a80000000000000003c424c50085600000000000001f22222628052b0000000001010909213939483950000000000000088909898a014ac000000000003e44484c4e520c5600000000023232327292929072a0000f919194139414141414051400000084909098a0a4a4a4a424a4000004446464a4e5052525212540001e23242426262828282a0a2a0000000109212121313131484158000000080848c8c8c8c9ca820ac0003c404446484848505454145400000001822242425252828082b00000000c80111212929294841580000000007c84849098a4a41ca8000383c3c484c4c4c505050145000000000000232525252525062900000000000000012131313021480000000000000009098989810a000000000000363c3c484a4a0c4c0001a1b1b232323232323230a230000009899112121212121204920000005050707088909090902494000000022282c424646464a104a00000000015171f21212124072600000000909090a8b8c9112841300004c4c4c4c5458606c6c7028940000000002626282c3434360e4c00000000000141416181a1c06260000000000a0a8a8b8c8d8e0392800048505050505050687070288c000000000002024243236360c480000000000000000f111212042400000000000000007890989821180000000000040484848707818840001a1e1e242a3434383c3c143c000000e0e0f131314151a1a091f0000787878808898a0a0a0b050f8000303c444c505050505c60287a024282a2a2a282a2a2e322e1838d0d0d1012141214141414140c1d00007070707080888088888851000000000000038383c383c3c1888000000000000000001e1c1c06480000000000000000000000c0126)
  | 6,2 => (47,136,94,0x46014800000000000000011118092400000000000404044460449000000f8fcfd0915151c1d200000000004042444446054900000000f50109111514192400000414141434546460748f50505050d1519191918291803b3f42444647474747094700dcdcfd0911191d1d1c252000000404040414346460749000001010101051111241d24000003a3a3f40414148074a000000d8d8e8e8e8fd181d2c000000000003638424a044b0000000000000000010c0530000000000000000000000000000000000000000012c052c0000000000000000049014c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c052c0000000000000000048014c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128052c0000000000000000048014c0000000000000000010805300000000000000404047034b000000000105051d1d1c15240363746464646464646094600d8d9050d151d1d1d1c251c037373f3f3f3f444647094800000000dce4ed050d14192400000383a3c3d3d3d3d0749000000d4d4d4d4dce4ec1d280000036363636363636074b000000000000d4d4d4f4112c0000000000000000035014c0000000000000000000000000000000000000000034014b000000000000000000c80530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034014b000000000000000000c40530000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033014b000000000000000000c405300000000000000000035014c00000000000000d0e4e40d2c00000000037373a4446054900d8d8d8f50909091918251803636363b3b3c3d4242094700dcdcdce0e4ecf0f0f025200000037393b3c3c3c3c0748000000e0e8f0f4f4f4f41d24000353535383a3c3d3d0849d8d8d8d8e0e4ecf8f8fc292000000363637393d3d3e074900000000dcdce4ecf4fc1924000003738383a3c3e3f0748d4dcdc00000000f4fcfc29180000000000000003c3e0248)
  | 7,1 => (48,145,103,0x44440244000000000000000088888a068a000000000000010d0d0d14111800000000021222222222303230000000000404344444545064700000000000082828a8c8c0a8e0000010505050919191918211800020a12121212223a3a384a3800000003e41424346474707480000000000007e80888c900a9000000000000000010d111c0d240000000000000002222a401a4800000000000444546484805480000000000000000868a8c0692000000000000000001151c09240000000000000002323a381a4000000000045454646464606460000000000008c8e8e8e8e0a8e0000000000011d21212120152000000000000232323232402a4800000000000000000474902490000000000000000008a8c0494000000000000000001191c092c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000414a4b034b000000000000000082969806980000000000000001090d100d3400000000000000000202081268000000000000000003f40024e00000000000000007e8080069c0000000000010105050908153400000000000000000001f00a70000000000000000000000000000000000000000000000000000000000000000000000012c052c00000000000000000001d80a60000000000000000000000000000000000000000000000000000000000000000000001212009240000000000022a323232302a3000000000000454646474705470000000000008c8e8e8e8e0a90000000000001151515151815240000000000000000021a181248000000000000000003a3b024a000000000000000000767804960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020202001a58000000000000000414141034c0000000000000000848484069a000000000000000000f9040934000000000000000001f1f812700000000000000003f4040034e00000000000080828284840a9a000000000000000000fd00093800000000000000000001f80a70000000000000000004041024d0000000000007c7e8282840a9600000000000000010505080d3000000000000002121212182260000000000003e42424747054b000000007e86868a888a900e92fd091111111519191919182d1a020a1a2a2a2a32323a3a385a38000434444454647474747094800888884848a8a8a8a8c8c1490000101090d0910011111142524000000000000000002223012480000000000000004548480348000000000000000086868a06920000000000000000010d1809240000000000000002222a281a400000000000000000046460246)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)
def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

theorem verified_1 : verifiedLayers7 stages 1 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k <;> rfl

def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩
theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0.out rfl)
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩
theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0.out rfl)
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 32 = true) := ⟨by decide +kernel⟩
theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_zero (RO 2 2)) v_2_2_0.out rfl)
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 58 = true) := ⟨by decide +kernel⟩
theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 58 rfl
    (every_append 58 (every_zero (RO 2 3)) v_2_3_0.out rfl)
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 64 = true) := ⟨by decide +kernel⟩
def v_2_4_1 : Holds (everyFrom (RO 2 4) 64 25 = true) := ⟨by decide +kernel⟩
theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 89 rfl
    (every_append 89 (every_append 64 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl)
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 126 = true) := ⟨by decide +kernel⟩
def v_2_5_1 : Holds (everyFrom (RO 2 5) 126 7 = true) := ⟨by decide +kernel⟩
theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 133 rfl
    (every_append 133 (every_append 126 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl)
theorem verified_2 : verifiedLayers7 stages 2 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_2_0
  · exact v_2_1
  · exact v_2_2
  · exact v_2_3
  · exact v_2_4
  · exact v_2_5

def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 16 = true) := ⟨by decide +kernel⟩
theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_zero (RO 3 0)) v_3_0_0.out rfl)
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 32 = true) := ⟨by decide +kernel⟩
theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_zero (RO 3 1)) v_3_1_0.out rfl)
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 35 = true) := ⟨by decide +kernel⟩
def v_3_2_1 : Holds (everyFrom (RO 3 2) 35 27 = true) := ⟨by decide +kernel⟩
theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 62 rfl
    (every_append 62 (every_append 35 (every_zero (RO 3 2)) v_3_2_0.out rfl) v_3_2_1.out rfl)
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 42 = true) := ⟨by decide +kernel⟩
def v_3_3_1 : Holds (everyFrom (RO 3 3) 42 8 = true) := ⟨by decide +kernel⟩
def v_3_3_2 : Holds (everyFrom (RO 3 3) 50 15 = true) := ⟨by decide +kernel⟩
def v_3_3_3 : Holds (everyFrom (RO 3 3) 65 36 = true) := ⟨by decide +kernel⟩
theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 101 rfl
    (every_append 101 (every_append 65 (every_append 50 (every_append 42 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl) v_3_3_3.out rfl)
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 64 = true) := ⟨by decide +kernel⟩
def v_3_4_1 : Holds (everyFrom (RO 3 4) 64 27 = true) := ⟨by decide +kernel⟩
def v_3_4_2 : Holds (everyFrom (RO 3 4) 91 55 = true) := ⟨by decide +kernel⟩
def v_3_4_3 : Holds (everyFrom (RO 3 4) 146 10 = true) := ⟨by decide +kernel⟩
theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 156 rfl
    (every_append 156 (every_append 146 (every_append 91 (every_append 64 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl)
theorem verified_3 : verifiedLayers7 stages 3 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4

def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 32 = true) := ⟨by decide +kernel⟩
theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_zero (RO 4 0)) v_4_0_0.out rfl)
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 31 = true) := ⟨by decide +kernel⟩
def v_4_1_1 : Holds (everyFrom (RO 4 1) 31 28 = true) := ⟨by decide +kernel⟩
theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 59 rfl
    (every_append 59 (every_append 31 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl)
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 43 = true) := ⟨by decide +kernel⟩
def v_4_2_1 : Holds (everyFrom (RO 4 2) 43 34 = true) := ⟨by decide +kernel⟩
def v_4_2_2 : Holds (everyFrom (RO 4 2) 77 15 = true) := ⟨by decide +kernel⟩
theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 92 rfl
    (every_append 92 (every_append 77 (every_append 43 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl)
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 124 = true) := ⟨by decide +kernel⟩
def v_4_3_1 : Holds (everyFrom (RO 4 3) 124 12 = true) := ⟨by decide +kernel⟩
theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 136 rfl
    (every_append 136 (every_append 124 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl)
theorem verified_4 : verifiedLayers7 stages 4 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3

def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 14 = true) := ⟨by decide +kernel⟩
def v_5_0_1 : Holds (everyFrom (RO 5 0) 14 13 = true) := ⟨by decide +kernel⟩
def v_5_0_2 : Holds (everyFrom (RO 5 0) 27 23 = true) := ⟨by decide +kernel⟩
def v_5_0_3 : Holds (everyFrom (RO 5 0) 50 9 = true) := ⟨by decide +kernel⟩
theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 59 rfl
    (every_append 59 (every_append 50 (every_append 27 (every_append 14 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl)
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 24 = true) := ⟨by decide +kernel⟩
def v_5_1_1 : Holds (everyFrom (RO 5 1) 24 12 = true) := ⟨by decide +kernel⟩
def v_5_1_2 : Holds (everyFrom (RO 5 1) 36 9 = true) := ⟨by decide +kernel⟩
def v_5_1_3 : Holds (everyFrom (RO 5 1) 45 37 = true) := ⟨by decide +kernel⟩
def v_5_1_4 : Holds (everyFrom (RO 5 1) 82 8 = true) := ⟨by decide +kernel⟩
theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 90 rfl
    (every_append 90 (every_append 82 (every_append 45 (every_append 36 (every_append 24 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl)
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 84 = true) := ⟨by decide +kernel⟩
def v_5_2_1 : Holds (everyFrom (RO 5 2) 84 51 = true) := ⟨by decide +kernel⟩
theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 135 rfl
    (every_append 135 (every_append 84 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl)
theorem verified_5 : verifiedLayers7 stages 5 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2

def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 22 = true) := ⟨by decide +kernel⟩
def v_6_0_1 : Holds (everyFrom (RO 6 0) 22 18 = true) := ⟨by decide +kernel⟩
def v_6_0_2 : Holds (everyFrom (RO 6 0) 40 20 = true) := ⟨by decide +kernel⟩
def v_6_0_3 : Holds (everyFrom (RO 6 0) 60 22 = true) := ⟨by decide +kernel⟩
def v_6_0_4 : Holds (everyFrom (RO 6 0) 82 10 = true) := ⟨by decide +kernel⟩
theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 92 rfl
    (every_append 92 (every_append 82 (every_append 60 (every_append 40 (every_append 22 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl)
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 91 = true) := ⟨by decide +kernel⟩
def v_6_1_1 : Holds (everyFrom (RO 6 1) 91 42 = true) := ⟨by decide +kernel⟩
def v_6_1_2 : Holds (everyFrom (RO 6 1) 133 3 = true) := ⟨by decide +kernel⟩
theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 136 rfl
    (every_append 136 (every_append 133 (every_append 91 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl)
theorem verified_6 : verifiedLayers7 stages 6 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1

def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 134 = true) := ⟨by decide +kernel⟩
def v_7_0_1 : Holds (everyFrom (RO 7 0) 134 11 = true) := ⟨by decide +kernel⟩
theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 145 rfl
    (every_append 145 (every_append 134 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl)
theorem verified_7 : verifiedLayers7 stages 7 = true := by
  apply verifiedLayers7_intro
  intro k hk
  interval_cases k
  · exact v_7_0

theorem verified (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : verifiedLayers7 stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7
end St0

namespace B143

def cut : ℕ → ℕ | 1 => 0 | 2 => 182 | 3 => 182 | 4 => 185 | 5 => 187 | 6 => 187 | 7 => 180 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 66 | 3 => 100 | 4 => 123 | 5 => 137 | 6 => 140 | 7 => 142 | 8 => 143 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 158 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (158 - 143) (cut r) 143 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 66)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 66) (Nat.pow 2 100)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 66) (Nat.pow 2 100) (Nat.pow 2 123)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 66) (Nat.pow 2 100) (Nat.pow 2 123) (Nat.pow 2 137)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 66) (Nat.pow 2 100) (Nat.pow 2 123) (Nat.pow 2 137) (Nat.pow 2 140)

theorem comp2 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 66 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 66 from rfl, show cb 3 = 100 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 66 from rfl, show cb 3 = 100 from rfl, show cb 4 = 123 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 66 from rfl, show cb 3 = 100 from rfl, show cb 4 = 123 from rfl, show cb 5 = 137 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 66 from rfl, show cb 3 = 100 from rfl, show cb 4 = 123 from rfl, show cb 5 = 137 from rfl, show cb 6 = 140 from rfl] at h; exact h

abbrev Fb143 : Nat := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 143)

def a_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 142 (fcommon Fb143 (Nat.pow 2 142)) → False) :=
  ⟨fun hst => Bool.false_ne_true ((by decide +kernel : K6 (Nat.pow 2 142) (fcommon Fb143 (Nat.pow 2 142)) false = false).symm.trans (comp6 c 142 _ hst false))⟩

def reject {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 7 143 Fb143 → False) :=
  ⟨nd c (cp (a_142 c).out)⟩

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 158) (hN : 158 ∈ A) (hbA : 143 ∈ A) (hle : ∀ y ∈ A.erase 158, y ≤ 143) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => (reject c).out hst) A hA hN hbA hle hcard
end B143

namespace B144

def cut : ℕ → ℕ | 1 => 0 | 2 => 182 | 3 => 182 | 4 => 185 | 5 => 186 | 6 => 186 | 7 => 184 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 62 | 3 => 94 | 4 => 119 | 5 => 134 | 6 => 136 | 7 => 141 | 8 => 144 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 158 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (158 - 144) (cut r) 144 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 62)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 62) (Nat.pow 2 94)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 62) (Nat.pow 2 94) (Nat.pow 2 119)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 62) (Nat.pow 2 94) (Nat.pow 2 119) (Nat.pow 2 134)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 62) (Nat.pow 2 94) (Nat.pow 2 119) (Nat.pow 2 134) (Nat.pow 2 136)

theorem comp2 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 62 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 62 from rfl, show cb 3 = 94 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 62 from rfl, show cb 3 = 94 from rfl, show cb 4 = 119 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 62 from rfl, show cb 3 = 94 from rfl, show cb 4 = 119 from rfl, show cb 5 = 134 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 62 from rfl, show cb 3 = 94 from rfl, show cb 4 = 119 from rfl, show cb 5 = 134 from rfl, show cb 6 = 136 from rfl] at h; exact h

abbrev Fb144 : Nat := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 144)

def a_141 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 141 (fcommon Fb144 (Nat.pow 2 141)) → False) :=
  ⟨fun hst => Bool.false_ne_true ((by decide +kernel : K6 (Nat.pow 2 141) (fcommon Fb144 (Nat.pow 2 141)) false = false).symm.trans (comp6 c 141 _ hst false))⟩
def a_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 142 (fcommon Fb144 (Nat.pow 2 142)) → False) :=
  ⟨fun hst => Bool.false_ne_true ((by decide +kernel : K6 (Nat.pow 2 142) (fcommon Fb144 (Nat.pow 2 142)) false = false).symm.trans (comp6 c 142 _ hst false))⟩
def a_143 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 143 (fcommon Fb144 (Nat.pow 2 143)) → False) :=
  ⟨fun hst => Bool.false_ne_true ((by decide +kernel : K6 (Nat.pow 2 143) (fcommon Fb144 (Nat.pow 2 143)) false = false).symm.trans (comp6 c 143 _ hst false))⟩

def reject {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 7 144 Fb144 → False) :=
  ⟨nd c (cj (cp (a_141 c).out) (cj (cp (a_142 c).out) (cp (a_143 c).out)))⟩

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 158) (hN : 158 ∈ A) (hbA : 144 ∈ A) (hle : ∀ y ∈ A.erase 158, y ≤ 144) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => (reject c).out hst) A hA hN hbA hle hcard
end B144

namespace B145

def cut : ℕ → ℕ | 1 => 0 | 2 => 179 | 3 => 185 | 4 => 185 | 5 => 183 | 6 => 179 | 7 => 184 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 45 | 3 => 69 | 4 => 100 | 5 => 123 | 6 => 131 | 7 => 141 | 8 => 145 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 158 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (158 - 145) (cut r) 145 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 45)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 45) (Nat.pow 2 69)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 45) (Nat.pow 2 69) (Nat.pow 2 100)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 45) (Nat.pow 2 69) (Nat.pow 2 100) (Nat.pow 2 123)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 45) (Nat.pow 2 69) (Nat.pow 2 100) (Nat.pow 2 123) (Nat.pow 2 131)

theorem comp2 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 45 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 45 from rfl, show cb 3 = 69 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 45 from rfl, show cb 3 = 69 from rfl, show cb 4 = 100 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 45 from rfl, show cb 3 = 69 from rfl, show cb 4 = 100 from rfl, show cb 5 = 123 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 45 from rfl, show cb 3 = 69 from rfl, show cb 4 = 100 from rfl, show cb 5 = 123 from rfl, show cb 6 = 131 from rfl] at h; exact h

abbrev Fb145 : Nat := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 145)

def a_141 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 141 (fcommon Fb145 (Nat.pow 2 141)) → False) :=
  ⟨nd c (cj (R5 c 131 138) (R5 c 138 141))⟩
def a_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 142 (fcommon Fb145 (Nat.pow 2 142)) → False) :=
  ⟨nd c (cj (R5 c 131 138) (R5 c 138 142))⟩
def a_143 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 143 (fcommon Fb145 (Nat.pow 2 143)) → False) :=
  ⟨nd c (cj (R5 c 131 139) (cj (R5 c 139 142) (R5 c 142 143)))⟩
def a_144 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 144 (fcommon Fb145 (Nat.pow 2 144)) → False) :=
  ⟨nd c (cj (R5 c 131 139) (cj (R5 c 139 143) (R5 c 143 144)))⟩

def reject {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 7 145 Fb145 → False) :=
  ⟨nd c (cj (cp (a_141 c).out) (cj (cp (a_142 c).out) (cj (cp (a_143 c).out) (cp (a_144 c).out))))⟩

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 158) (hN : 158 ∈ A) (hbA : 145 ∈ A) (hle : ∀ y ∈ A.erase 158, y ≤ 145) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => (reject c).out hst) A hA hN hbA hle hcard
end B145

namespace B146

def cut : ℕ → ℕ | 1 => 0 | 2 => 178 | 3 => 196 | 4 => 184 | 5 => 182 | 6 => 182 | 7 => 184 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 41 | 3 => 64 | 4 => 95 | 5 => 118 | 6 => 131 | 7 => 140 | 8 => 146 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 158 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (158 - 146) (cut r) 146 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 41)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 41) (Nat.pow 2 64)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 41) (Nat.pow 2 64) (Nat.pow 2 95)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 41) (Nat.pow 2 64) (Nat.pow 2 95) (Nat.pow 2 118)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 41) (Nat.pow 2 64) (Nat.pow 2 95) (Nat.pow 2 118) (Nat.pow 2 131)

theorem comp2 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 41 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 41 from rfl, show cb 3 = 64 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 41 from rfl, show cb 3 = 64 from rfl, show cb 4 = 95 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 41 from rfl, show cb 3 = 64 from rfl, show cb 4 = 95 from rfl, show cb 5 = 118 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 41 from rfl, show cb 3 = 64 from rfl, show cb 4 = 95 from rfl, show cb 5 = 118 from rfl, show cb 6 = 131 from rfl] at h; exact h

abbrev Fb146 : Nat := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 146)

def a_140 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 140 (fcommon Fb146 (Nat.pow 2 140)) → False) :=
  ⟨nd c (cj (R5 c 131 134) (cj (R5 c 134 135) (cj (R5 c 135 138) (R5 c 138 140))))⟩
def a_141 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 141 (fcommon Fb146 (Nat.pow 2 141)) → False) :=
  ⟨nd c (cj (R5 c 131 136) (cj (R5 c 136 139) (R5 c 139 141)))⟩
def a_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 142 (fcommon Fb146 (Nat.pow 2 142)) → False) :=
  ⟨nd c (cj (R5 c 131 135) (cj (R5 c 135 138) (cj (R5 c 138 140) (R5 c 140 142))))⟩
def a_143 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 143 (fcommon Fb146 (Nat.pow 2 143)) → False) :=
  ⟨nd c (cj (R5 c 131 136) (cj (R5 c 136 140) (cj (R5 c 140 142) (R5 c 142 143))))⟩
def a_144 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 144 (fcommon Fb146 (Nat.pow 2 144)) → False) :=
  ⟨nd c (cj (R5 c 131 136) (cj (R5 c 136 139) (cj (R5 c 139 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (R5 c 143 144))))))⟩
def a_145 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 145 (fcommon Fb146 (Nat.pow 2 145)) → False) :=
  ⟨nd c (cj (R5 c 131 137) (cj (R5 c 137 140) (cj (R5 c 140 142) (cj (R5 c 142 144) (R5 c 144 145)))))⟩

def reject {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 7 146 Fb146 → False) :=
  ⟨nd c (cj (cp (a_140 c).out) (cj (cp (a_141 c).out) (cj (cp (a_142 c).out) (cj (cp (a_143 c).out) (cj (cp (a_144 c).out) (cp (a_145 c).out))))))⟩

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 158) (hN : 158 ∈ A) (hbA : 146 ∈ A) (hle : ∀ y ∈ A.erase 158, y ≤ 146) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => (reject c).out hst) A hA hN hbA hle hcard
end B146

namespace B147

def cut : ℕ → ℕ | 1 => 0 | 2 => 179 | 3 => 197 | 4 => 183 | 5 => 181 | 6 => 182 | 7 => 183 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 38 | 3 => 60 | 4 => 91 | 5 => 113 | 6 => 130 | 7 => 139 | 8 => 147 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 158 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (158 - 147) (cut r) 147 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 38)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 38) (Nat.pow 2 60)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 38) (Nat.pow 2 60) (Nat.pow 2 91)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 38) (Nat.pow 2 60) (Nat.pow 2 91) (Nat.pow 2 113)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 38) (Nat.pow 2 60) (Nat.pow 2 91) (Nat.pow 2 113) (Nat.pow 2 130)

theorem comp2 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 38 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl, show cb 4 = 91 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl, show cb 4 = 91 from rfl, show cb 5 = 113 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 38 from rfl, show cb 3 = 60 from rfl, show cb 4 = 91 from rfl, show cb 5 = 113 from rfl, show cb 6 = 130 from rfl] at h; exact h

abbrev Fb147 : Nat := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 147)

def a_139 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 139 (fcommon Fb147 (Nat.pow 2 139)) → False) :=
  ⟨nd c (cj (R5 c 130 134) (cj (R5 c 134 137) (R5 c 137 139)))⟩
def a_140 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 140 (fcommon Fb147 (Nat.pow 2 140)) → False) :=
  ⟨nd c (cj (R5 c 130 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (R5 c 138 140))))⟩
def a_141 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 141 (fcommon Fb147 (Nat.pow 2 141)) → False) :=
  ⟨nd c (cj (R5 c 130 135) (cj (R5 c 135 137) (cj (R5 c 137 140) (R5 c 140 141))))⟩
def a_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 142 (fcommon Fb147 (Nat.pow 2 142)) → False) :=
  ⟨nd c (cj (R5 c 130 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (cj (R5 c 139 141) (R5 c 141 142)))))⟩
def a_143 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 143 (fcommon Fb147 (Nat.pow 2 143)) → False) :=
  ⟨nd c (cj (R5 c 130 136) (cj (R5 c 136 138) (cj (R5 c 138 140) (cj (R5 c 140 142) (R5 c 142 143)))))⟩
def a_144 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 144 (fcommon Fb147 (Nat.pow 2 144)) → False) :=
  ⟨nd c (cj (R5 c 130 135) (cj (R5 c 135 137) (cj (R5 c 137 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (R5 c 142 144))))))⟩
def a_145 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 145 (fcommon Fb147 (Nat.pow 2 145)) → False) :=
  ⟨nd c (cj (R5 c 130 135) (cj (R5 c 135 138) (cj (R5 c 138 141) (cj (R5 c 141 143) (cj (R5 c 143 144) (R5 c 144 145))))))⟩
def a_146 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 146 (fcommon Fb147 (Nat.pow 2 146)) → False) :=
  ⟨nd c (cj (R5 c 130 134) (cj (R5 c 134 137) (cj (R5 c 137 140) (cj (R5 c 140 142) (cj (R5 c 142 144) (cj (R5 c 144 145) (R5 c 145 146)))))))⟩

def reject {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 7 147 Fb147 → False) :=
  ⟨nd c (cj (cp (a_139 c).out) (cj (cp (a_140 c).out) (cj (cp (a_141 c).out) (cj (cp (a_142 c).out) (cj (cp (a_143 c).out) (cj (cp (a_144 c).out) (cj (cp (a_145 c).out) (cp (a_146 c).out))))))))⟩

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 158) (hN : 158 ∈ A) (hbA : 147 ∈ A) (hle : ∀ y ∈ A.erase 158, y ≤ 147) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => (reject c).out hst) A hA hN hbA hle hcard
end B147

namespace B148

def cut : ℕ → ℕ | 1 => 0 | 2 => 177 | 3 => 197 | 4 => 184 | 5 => 180 | 6 => 182 | 7 => 195 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 36 | 3 => 56 | 4 => 88 | 5 => 110 | 6 => 128 | 7 => 136 | 8 => 148 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 158 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (158 - 148) (cut r) 148 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 36)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 36) (Nat.pow 2 56)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 36) (Nat.pow 2 56) (Nat.pow 2 88)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 36) (Nat.pow 2 56) (Nat.pow 2 88) (Nat.pow 2 110)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 36) (Nat.pow 2 56) (Nat.pow 2 88) (Nat.pow 2 110) (Nat.pow 2 128)

theorem comp2 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl, show cb 3 = 56 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl, show cb 3 = 56 from rfl, show cb 4 = 88 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl, show cb 3 = 56 from rfl, show cb 4 = 88 from rfl, show cb 5 = 110 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 36 from rfl, show cb 3 = 56 from rfl, show cb 4 = 88 from rfl, show cb 5 = 110 from rfl, show cb 6 = 128 from rfl] at h; exact h

abbrev Fb148 : Nat := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 148)

def a_136 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 136 (fcommon Fb148 (Nat.pow 2 136)) → False) :=
  ⟨nd c (cj (R5 c 128 132) (cj (R5 c 132 135) (R5 c 135 136)))⟩
def a_137 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 137 (fcommon Fb148 (Nat.pow 2 137)) → False) :=
  ⟨nd c (cj (R5 c 128 132) (cj (R5 c 132 135) (R5 c 135 137)))⟩
def a_138 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 138 (fcommon Fb148 (Nat.pow 2 138)) → False) :=
  ⟨nd c (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (R5 c 137 138)))))))⟩
def a_139 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 139 (fcommon Fb148 (Nat.pow 2 139)) → False) :=
  ⟨nd c (cj (R5 c 128 133) (cj (R5 c 133 136) (cj (R5 c 136 138) (R5 c 138 139))))⟩
def a_140 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 140 (fcommon Fb148 (Nat.pow 2 140)) → False) :=
  ⟨nd c (cj (R5 c 128 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (cj (cp (nd c (cj (R4 c 110 137) (R4 c 137 138)))) (R5 c 139 140))))))⟩
def a_141 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 141 (fcommon Fb148 (Nat.pow 2 141)) → False) :=
  ⟨nd c (cj (R5 c 128 133) (cj (R5 c 133 136) (cj (R5 c 136 138) (cj (R5 c 138 139) (R5 c 139 141)))))⟩
set_option maxHeartbeats 0 in
def a_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 142 (fcommon Fb148 (Nat.pow 2 142)) → False) :=
  ⟨nd c (cj (R5 c 128 133) (cj (R5 c 133 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (cp (nd c (cj (R4 c 110 137) (R4 c 137 138)))) (cj (R5 c 139 140) (cj (R5 c 140 141) (R5 c 141 142))))))))⟩
def a_143 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 143 (fcommon Fb148 (Nat.pow 2 143)) → False) :=
  ⟨nd c (cj (R5 c 128 134) (cj (R5 c 134 137) (cj (R5 c 137 138) (cj (cp (nd c (cj (R4 c 110 132) (R4 c 132 138)))) (cj (R5 c 139 141) (R5 c 141 143))))))⟩
set_option maxHeartbeats 0 in
def a_144 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 144 (fcommon Fb148 (Nat.pow 2 144)) → False) :=
  ⟨nd c (cj (R5 c 128 131) (cj (R5 c 131 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (cp (nd c (cj (R4 c 110 138) (R4 c 138 140)))) (cj (R5 c 141 142) (cj (R5 c 142 143) (R5 c 143 144))))))))))⟩
set_option maxHeartbeats 0 in
def a_145 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 145 (fcommon Fb148 (Nat.pow 2 145)) → False) :=
  ⟨nd c (cj (R5 c 128 132) (cj (R5 c 132 134) (cj (R5 c 134 138) (cj (R5 c 138 139) (cj (R5 c 139 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (R5 c 144 145)))))))))⟩
set_option maxHeartbeats 0 in
def a_146 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 146 (fcommon Fb148 (Nat.pow 2 146)) → False) :=
  ⟨nd c (cj (R5 c 128 132) (cj (R5 c 132 134) (cj (R5 c 134 135) (cj (R5 c 135 138) (cj (R5 c 138 139) (cj (R5 c 139 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 110 138) (R4 c 138 144)))) (R5 c 145 146)))))))))))⟩
set_option maxHeartbeats 0 in
def a_147 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 147 (fcommon Fb148 (Nat.pow 2 147)) → False) :=
  ⟨nd c (cj (R5 c 128 132) (cj (R5 c 132 135) (cj (R5 c 135 138) (cj (R5 c 138 139) (cj (R5 c 139 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (R5 c 145 146) (cp (nd c (cj (R4 c 110 143) (R4 c 143 146))))))))))))))⟩

def reject {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 7 148 Fb148 → False) :=
  ⟨nd c (cj (cp (a_136 c).out) (cj (cp (a_137 c).out) (cj (cp (a_138 c).out) (cj (cp (a_139 c).out) (cj (cp (a_140 c).out) (cj (cp (a_141 c).out) (cj (cp (a_142 c).out) (cj (cp (a_143 c).out) (cj (cp (a_144 c).out) (cj (cp (a_145 c).out) (cj (cp (a_146 c).out) (cp (a_147 c).out))))))))))))⟩

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 158) (hN : 158 ∈ A) (hbA : 148 ∈ A) (hle : ∀ y ∈ A.erase 158, y ≤ 148) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => (reject c).out hst) A hA hN hbA hle hcard
end B148

namespace B149

def cut : ℕ → ℕ | 1 => 0 | 2 => 178 | 3 => 197 | 4 => 183 | 5 => 174 | 6 => 182 | 7 => 199 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 34 | 3 => 51 | 4 => 84 | 5 => 107 | 6 => 126 | 7 => 136 | 8 => 149 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 158 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (158 - 149) (cut r) 149 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 34)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 34) (Nat.pow 2 51)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 34) (Nat.pow 2 51) (Nat.pow 2 84)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 34) (Nat.pow 2 51) (Nat.pow 2 84) (Nat.pow 2 107)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 34) (Nat.pow 2 51) (Nat.pow 2 84) (Nat.pow 2 107) (Nat.pow 2 126)

theorem comp2 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl, show cb 3 = 51 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl, show cb 3 = 51 from rfl, show cb 4 = 84 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl, show cb 3 = 51 from rfl, show cb 4 = 84 from rfl, show cb 5 = 107 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl, show cb 3 = 51 from rfl, show cb 4 = 84 from rfl, show cb 5 = 107 from rfl, show cb 6 = 126 from rfl] at h; exact h

abbrev Fb149 : Nat := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 149)

def a_136 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 136 (fcommon Fb149 (Nat.pow 2 136)) → False) :=
  ⟨nd c (cj (R5 c 126 131) (cj (R5 c 131 134) (R5 c 134 136)))⟩
def a_137 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 137 (fcommon Fb149 (Nat.pow 2 137)) → False) :=
  ⟨nd c (cj (R5 c 126 131) (cj (R5 c 131 134) (cj (R5 c 134 136) (R5 c 136 137))))⟩
def a_138 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 138 (fcommon Fb149 (Nat.pow 2 138)) → False) :=
  ⟨nd c (cj (R5 c 126 130) (cj (R5 c 130 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (R5 c 137 138)))))⟩
def a_139 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 139 (fcommon Fb149 (Nat.pow 2 139)) → False) :=
  ⟨nd c (cj (R5 c 126 131) (cj (R5 c 131 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (R5 c 138 139)))))⟩
set_option maxHeartbeats 0 in
def a_140 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 140 (fcommon Fb149 (Nat.pow 2 140)) → False) :=
  ⟨nd c (cj (R5 c 126 128) (cj (R5 c 128 130) (cj (R5 c 130 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (R5 c 139 140)))))))))))⟩
def a_141 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 141 (fcommon Fb149 (Nat.pow 2 141)) → False) :=
  ⟨nd c (cj (R5 c 126 130) (cj (R5 c 130 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (cj (R5 c 138 140) (R5 c 140 141))))))⟩
def a_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 142 (fcommon Fb149 (Nat.pow 2 142)) → False) :=
  ⟨nd c (cj (R5 c 126 130) (cj (R5 c 130 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (cj (R5 c 138 140) (cj (R5 c 140 141) (R5 c 141 142)))))))⟩
set_option maxHeartbeats 0 in
def a_143 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 143 (fcommon Fb149 (Nat.pow 2 143)) → False) :=
  ⟨nd c (cj (R5 c 126 129) (cj (R5 c 129 132) (cj (R5 c 132 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (cp (nd c (cj (R4 c 107 137) (R4 c 137 140)))) (cj (R5 c 141 142) (R5 c 142 143)))))))))⟩
set_option maxHeartbeats 0 in
def a_144 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 144 (fcommon Fb149 (Nat.pow 2 144)) → False) :=
  ⟨nd c (cj (R5 c 126 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (R5 c 143 144))))))))))⟩
set_option maxHeartbeats 0 in
def a_145 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 145 (fcommon Fb149 (Nat.pow 2 145)) → False) :=
  ⟨nd c (cj (R5 c 126 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (R5 c 144 145)))))))))))⟩
set_option maxHeartbeats 0 in
def a_146 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 146 (fcommon Fb149 (Nat.pow 2 146)) → False) :=
  ⟨nd c (cj (R5 c 126 130) (cj (R5 c 130 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (R5 c 135 138) (cj (R5 c 138 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (cp (nd c (cj (R4 c 107 138) (R4 c 138 143)))) (cj (R5 c 144 145) (R5 c 145 146))))))))))))⟩
set_option maxHeartbeats 0 in
def a_147 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 147 (fcommon Fb149 (Nat.pow 2 147)) → False) :=
  ⟨nd c (cj (R5 c 126 130) (cj (R5 c 130 133) (cj (R5 c 133 136) (cj (R5 c 136 137) (cj (R5 c 137 140) (cj (R5 c 140 141) (cj (R5 c 141 143) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (cp (nd c (cj (R4 c 107 141) (R4 c 141 145)))) (R5 c 146 147)))))))))))⟩
set_option maxHeartbeats 0 in
def a_148 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 148 (fcommon Fb149 (Nat.pow 2 148)) → False) :=
  ⟨nd c (cj (R5 c 126 130) (cj (R5 c 130 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (R5 c 145 146) (cj (R5 c 146 147) (cp (nd c (cj (R4 c 107 141) (R4 c 141 147)))))))))))))))))⟩

def reject {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 7 149 Fb149 → False) :=
  ⟨nd c (cj (cp (a_136 c).out) (cj (cp (a_137 c).out) (cj (cp (a_138 c).out) (cj (cp (a_139 c).out) (cj (cp (a_140 c).out) (cj (cp (a_141 c).out) (cj (cp (a_142 c).out) (cj (cp (a_143 c).out) (cj (cp (a_144 c).out) (cj (cp (a_145 c).out) (cj (cp (a_146 c).out) (cj (cp (a_147 c).out) (cp (a_148 c).out)))))))))))))⟩

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 158) (hN : 158 ∈ A) (hbA : 149 ∈ A) (hle : ∀ y ∈ A.erase 158, y ≤ 149) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => (reject c).out hst) A hA hN hbA hle hcard
end B149

namespace B150

def cut : ℕ → ℕ | 1 => 0 | 2 => 176 | 3 => 215 | 4 => 182 | 5 => 175 | 6 => 184 | 7 => 195 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 31 | 3 => 49 | 4 => 81 | 5 => 104 | 6 => 125 | 7 => 135 | 8 => 150 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 158 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (158 - 150) (cut r) 150 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 31)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 49)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 49) (Nat.pow 2 81)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 49) (Nat.pow 2 81) (Nat.pow 2 104)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 49) (Nat.pow 2 81) (Nat.pow 2 104) (Nat.pow 2 125)

theorem comp2 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 49 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 49 from rfl, show cb 4 = 81 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 49 from rfl, show cb 4 = 81 from rfl, show cb 5 = 104 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 49 from rfl, show cb 4 = 81 from rfl, show cb 5 = 104 from rfl, show cb 6 = 125 from rfl] at h; exact h

abbrev Fb150 : Nat := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 150)

def a_135 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 135 (fcommon Fb150 (Nat.pow 2 135)) → False) :=
  ⟨nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (R5 c 134 135))))⟩
def a_136 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 136 (fcommon Fb150 (Nat.pow 2 136)) → False) :=
  ⟨nd c (cj (R5 c 125 129) (cj (R5 c 129 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (R5 c 135 136)))))⟩
def a_137 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 137 (fcommon Fb150 (Nat.pow 2 137)) → False) :=
  ⟨nd c (cj (R5 c 125 128) (cj (R5 c 128 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (R5 c 136 137)))))⟩
def a_138 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 138 (fcommon Fb150 (Nat.pow 2 138)) → False) :=
  ⟨nd c (cj (R5 c 125 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (R5 c 137 138)))))))⟩
def a_139 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 139 (fcommon Fb150 (Nat.pow 2 139)) → False) :=
  ⟨nd c (cj (R5 c 125 128) (cj (R5 c 128 130) (cj (R5 c 130 133) (cj (R5 c 133 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (R5 c 137 139)))))))⟩
set_option maxHeartbeats 0 in
def a_140 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 140 (fcommon Fb150 (Nat.pow 2 140)) → False) :=
  ⟨nd c (cj (R5 c 125 128) (cj (R5 c 128 130) (cj (R5 c 130 131) (cj (R5 c 131 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (R5 c 139 140)))))))))⟩
def a_141 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 141 (fcommon Fb150 (Nat.pow 2 141)) → False) :=
  ⟨nd c (cj (R5 c 125 128) (cj (R5 c 128 131) (cj (R5 c 131 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (R5 c 140 141))))))))⟩
set_option maxHeartbeats 0 in
def a_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 142 (fcommon Fb150 (Nat.pow 2 142)) → False) :=
  ⟨nd c (cj (R5 c 125 126) (cj (cp (nd c (cj (R4 c 104 124) (R4 c 124 126)))) (cj (R5 c 127 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (R5 c 130 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 135) (cj (R5 c 135 136) (cj (cp (nd c (cj (R4 c 104 131) (R4 c 131 136)))) (cj (R5 c 137 138) (cj (cp (nd c (cj (R4 c 104 132) (R4 c 132 138)))) (cj (cp (nd c (cj (R4 c 104 137) (R4 c 137 139)))) (cj (cp (nd c (cj (R4 c 104 131) (R4 c 131 140)))) (cp (nd c (cj (R4 c 104 138) (R4 c 138 141)))))))))))))))))))⟩
set_option maxHeartbeats 0 in
def a_143 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 143 (fcommon Fb150 (Nat.pow 2 143)) → False) :=
  ⟨nd c (cj (R5 c 125 128) (cj (R5 c 128 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cp (nd c (cj (R4 c 104 138) (R4 c 138 142)))))))))))))))⟩
set_option maxHeartbeats 0 in
def a_144 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 144 (fcommon Fb150 (Nat.pow 2 144)) → False) :=
  ⟨nd c (cj (R5 c 125 128) (cj (R5 c 128 130) (cj (R5 c 130 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 138) (cj (cp (nd c (cj (R4 c 104 134) (R4 c 134 138)))) (cj (R5 c 139 140) (cj (cp (nd c (cj (R4 c 104 139) (R4 c 139 140)))) (cj (R5 c 141 142) (cj (cp (nd c (cj (R4 c 104 132) (R4 c 132 142)))) (R5 c 143 144))))))))))))⟩
set_option maxHeartbeats 0 in
def a_145 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 145 (fcommon Fb150 (Nat.pow 2 145)) → False) :=
  ⟨nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (cp (nd c (cj (R4 c 104 139) (R4 c 139 142)))) (cj (R5 c 143 144) (R5 c 144 145))))))))))))⟩
set_option maxHeartbeats 0 in
def a_146 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 146 (fcommon Fb150 (Nat.pow 2 146)) → False) :=
  ⟨nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (cj (R5 c 134 135) (cj (R5 c 135 137) (cj (R5 c 137 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (cp (nd c (cj (R4 c 104 124) (cj (R4 c 124 132) (cj (R4 c 132 140) (R4 c 140 142)))))) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 104 142) (R4 c 142 144)))) (R5 c 145 146))))))))))))⟩
set_option maxHeartbeats 0 in
def a_147 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 147 (fcommon Fb150 (Nat.pow 2 147)) → False) :=
  ⟨nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (cp (nd c (cj (R4 c 104 137) (R4 c 137 142)))) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 104 138) (R4 c 138 144)))) (cj (R5 c 145 146) (R5 c 146 147))))))))))))))⟩
set_option maxHeartbeats 0 in
def a_148 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 148 (fcommon Fb150 (Nat.pow 2 148)) → False) :=
  ⟨nd c (cj (R5 c 125 128) (cj (R5 c 128 130) (cj (R5 c 130 132) (cj (R5 c 132 133) (cj (R5 c 133 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (cp (nd c (cj (R4 c 104 132) (R4 c 132 138)))) (cj (R5 c 139 141) (cj (R5 c 141 142) (cj (cp (nd c (cj (R4 c 104 131) (R4 c 131 142)))) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (R5 c 145 146) (cj (cp (nd c (cj (R4 c 104 135) (R4 c 135 146)))) (R5 c 147 148)))))))))))))))))⟩
set_option maxHeartbeats 0 in
def a_149 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 149 (fcommon Fb150 (Nat.pow 2 149)) → False) :=
  ⟨nd c (cj (R5 c 125 129) (cj (R5 c 129 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (cj (R5 c 138 140) (cj (cp (nd c (cj (R4 c 104 138) (R4 c 138 140)))) (cj (R5 c 141 142) (cj (cp (nd c (cj (R4 c 104 137) (R4 c 137 142)))) (cj (R5 c 143 144) (cj (R5 c 144 145) (cj (R5 c 145 146) (cj (R5 c 146 147) (cj (R5 c 147 148) (cp (nd c (cj (R4 c 104 138) (R4 c 138 148))))))))))))))))))⟩

def reject {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 7 150 Fb150 → False) :=
  ⟨nd c (cj (cp (a_135 c).out) (cj (cp (a_136 c).out) (cj (cp (a_137 c).out) (cj (cp (a_138 c).out) (cj (cp (a_139 c).out) (cj (cp (a_140 c).out) (cj (cp (a_141 c).out) (cj (cp (a_142 c).out) (cj (cp (a_143 c).out) (cj (cp (a_144 c).out) (cj (cp (a_145 c).out) (cj (cp (a_146 c).out) (cj (cp (a_147 c).out) (cj (cp (a_148 c).out) (cp (a_149 c).out)))))))))))))))⟩

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 158) (hN : 158 ∈ A) (hbA : 150 ∈ A) (hle : ∀ y ∈ A.erase 158, y ≤ 150) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => (reject c).out hst) A hA hN hbA hle hcard
end B150

namespace B151

def cut : ℕ → ℕ | 1 => 0 | 2 => 174 | 3 => 214 | 4 => 183 | 5 => 174 | 6 => 180 | 7 => 195 | _ => 0
def cb : ℕ → ℕ | 1 => 0 | 2 => 29 | 3 => 47 | 4 => 79 | 5 => 102 | 6 => 124 | 7 => 134 | 8 => 151 | _ => 0
theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by interval_cases r <;> decide
theorem cb_le_N (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 158 := by interval_cases r <;> decide
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cb r ≤ bellGap 8 (158 - 151) (cut r) 151 (certified St0.stages r (8 - r)) := by
  interval_cases r
  · exact Nat.zero_le _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def K1 := k1 (Nat.pow 2 0)
noncomputable def K2 := k2 (Nat.pow 2 0) (Nat.pow 2 29)
noncomputable def K3 := k3 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 47)
noncomputable def K4 := k4 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 47) (Nat.pow 2 79)
noncomputable def K5 := k5 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 47) (Nat.pow 2 79) (Nat.pow 2 102)
noncomputable def K6 := k6 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 47) (Nat.pow 2 79) (Nat.pow 2 102) (Nat.pow 2 124)

theorem comp2 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 2 K2 := by have h := k2_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl] at h; exact h
theorem R2 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 2 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))
theorem comp3 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 3 K3 := by have h := k3_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 47 from rfl] at h; exact h
theorem R3 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 3 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))
theorem comp4 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 4 K4 := by have h := k4_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 47 from rfl, show cb 4 = 79 from rfl] at h; exact h
theorem R4 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 4 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))
theorem comp5 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 5 K5 := by have h := k5_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 47 from rfl, show cb 4 = 79 from rfl, show cb 5 = 102 from rfl] at h; exact h
theorem R5 {A : Finset ℕ} (c : Ctx A 158 cb) (lo hi : ℕ) {F : ℕ} (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false := by decide +kernel) : Cov A 5 F lo hi :=
  fun _ h1 h2 hf hst => Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))
theorem comp6 {A : Finset ℕ} (c : Ctx A 158 cb) : Complete A 6 K6 := by have h := k6_complete c; rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 47 from rfl, show cb 4 = 79 from rfl, show cb 5 = 102 from rfl, show cb 6 = 124 from rfl] at h; exact h

abbrev Fb151 : Nat := fcommon (fcommon F0 (Nat.pow 2 158)) (Nat.pow 2 151)

def a_134 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 134 (fcommon Fb151 (Nat.pow 2 134)) → False) :=
  ⟨nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (R5 c 133 134))))⟩
def a_135 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 135 (fcommon Fb151 (Nat.pow 2 135)) → False) :=
  ⟨nd c (cj (R5 c 124 127) (cj (R5 c 127 131) (cj (R5 c 131 133) (R5 c 133 135))))⟩
def a_136 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 136 (fcommon Fb151 (Nat.pow 2 136)) → False) :=
  ⟨nd c (cj (R5 c 124 127) (cj (R5 c 127 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (R5 c 135 136)))))⟩
def a_137 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 137 (fcommon Fb151 (Nat.pow 2 137)) → False) :=
  ⟨nd c (cj (R5 c 124 128) (cj (R5 c 128 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (R5 c 136 137)))))⟩
def a_138 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 138 (fcommon Fb151 (Nat.pow 2 138)) → False) :=
  ⟨nd c (cj (R5 c 124 127) (cj (R5 c 127 130) (cj (R5 c 130 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (R5 c 137 138))))))⟩
def a_139 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 139 (fcommon Fb151 (Nat.pow 2 139)) → False) :=
  ⟨nd c (cj (R5 c 124 127) (cj (R5 c 127 129) (cj (R5 c 129 131) (cj (R5 c 131 134) (cj (R5 c 134 136) (cj (R5 c 136 138) (R5 c 138 139)))))))⟩
set_option maxHeartbeats 0 in
def a_140 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 140 (fcommon Fb151 (Nat.pow 2 140)) → False) :=
  ⟨nd c (cj (R5 c 124 127) (cj (R5 c 127 129) (cj (R5 c 129 130) (cj (R5 c 130 132) (cj (R5 c 132 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (R5 c 139 140)))))))))⟩
set_option maxHeartbeats 0 in
def a_141 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 141 (fcommon Fb151 (Nat.pow 2 141)) → False) :=
  ⟨nd c (cj (R5 c 124 127) (cj (R5 c 127 130) (cj (R5 c 130 132) (cj (R5 c 132 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (R5 c 140 141)))))))))⟩
set_option maxHeartbeats 0 in
def a_142 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 142 (fcommon Fb151 (Nat.pow 2 142)) → False) :=
  ⟨nd c (cj (R5 c 124 127) (cj (R5 c 127 130) (cj (R5 c 130 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (R5 c 141 142)))))))))))⟩
set_option maxHeartbeats 0 in
def a_143 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 143 (fcommon Fb151 (Nat.pow 2 143)) → False) :=
  ⟨nd c (cj (R5 c 124 128) (cj (R5 c 128 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (R5 c 142 143)))))))))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def a_144 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 144 (fcommon Fb151 (Nat.pow 2 144)) → False) :=
  ⟨nd c (cj (R5 c 124 126) (cj (R5 c 126 128) (cj (R5 c 128 129) (cj (R5 c 129 130) (cj (cp (nd c (cj (R4 c 102 122) (R4 c 122 130)))) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 134) (cj (R5 c 134 135) (cj (cp (nd c (cj (R4 c 102 134) (R4 c 134 135)))) (cj (cp (nd c (cj (R4 c 102 135) (R4 c 135 136)))) (cj (R5 c 137 138) (cj (cp (nd c (cj (R4 c 102 135) (R4 c 135 138)))) (cj (cp (nd c (cj (R4 c 102 138) (R4 c 138 139)))) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 140)))) (cj (cp (nd c (cj (R4 c 102 138) (R4 c 138 141)))) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 142)))) (cp (nd c (cj (R4 c 102 135) (R4 c 135 143)))))))))))))))))))))⟩
set_option maxHeartbeats 0 in
def a_145 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 145 (fcommon Fb151 (Nat.pow 2 145)) → False) :=
  ⟨nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 132) (cj (R5 c 132 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cp (nd c (cj (R4 c 102 136) (R4 c 136 144))))))))))))))))⟩
set_option maxHeartbeats 0 in
def a_146 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 146 (fcommon Fb151 (Nat.pow 2 146)) → False) :=
  ⟨nd c (cj (R5 c 124 127) (cj (R5 c 127 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (R5 c 138 140) (cj (R5 c 140 141) (cj (cp (nd c (cj (R4 c 102 138) (R4 c 138 141)))) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 144)))) (R5 c 145 146))))))))))))))⟩
set_option maxHeartbeats 0 in
def a_147 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 147 (fcommon Fb151 (Nat.pow 2 147)) → False) :=
  ⟨nd c (cj (R5 c 124 128) (cj (R5 c 128 130) (cj (R5 c 130 132) (cj (R5 c 132 134) (cj (R5 c 134 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 141) (cj (R5 c 141 142) (cj (R5 c 142 143) (cj (cp (nd c (cj (R4 c 102 137) (R4 c 137 143)))) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 144)))) (cj (R5 c 145 146) (R5 c 146 147)))))))))))))))⟩
set_option maxHeartbeats 0 in
def a_148 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 148 (fcommon Fb151 (Nat.pow 2 148)) → False) :=
  ⟨nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 137) (cj (R5 c 137 138) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 138)))) (cj (R5 c 139 140) (cj (R5 c 140 142) (cj (R5 c 142 143) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 102 138) (R4 c 138 144)))) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 145)))) (cj (cp (nd c (cj (R4 c 102 145) (R4 c 145 146)))) (R5 c 147 148)))))))))))))))⟩
set_option maxHeartbeats 0 in
def a_149 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 149 (fcommon Fb151 (Nat.pow 2 149)) → False) :=
  ⟨nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 136) (cj (R5 c 136 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 140)))) (cj (R5 c 141 143) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 144)))) (cj (R5 c 145 146) (cj (R5 c 146 147) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 147)))) (R5 c 148 149))))))))))))))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def a_150 {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 6 150 (fcommon Fb151 (Nat.pow 2 150)) → False) :=
  ⟨nd c (cj (R5 c 124 128) (cj (R5 c 128 131) (cj (R5 c 131 133) (cj (R5 c 133 135) (cj (R5 c 135 136) (cj (R5 c 136 137) (cj (R5 c 137 138) (cj (R5 c 138 139) (cj (R5 c 139 140) (cj (R5 c 140 141) (cj (R5 c 141 142) (cj (cp (nd c (cj (R4 c 102 136) (R4 c 136 142)))) (cj (R5 c 143 144) (cj (cp (nd c (cj (R4 c 102 135) (R4 c 135 144)))) (cj (R5 c 145 146) (cj (R5 c 146 147) (cj (cp (nd c (cj (R4 c 102 145) (R4 c 145 147)))) (cj (R5 c 148 149) (cp (nd c (cj (R4 c 102 136) (R4 c 136 149))))))))))))))))))))))⟩

def reject {A : Finset ℕ} (c : Ctx A 158 cb) : Holds (St A 7 151 Fb151 → False) :=
  ⟨nd c (cj (cp (a_134 c).out) (cj (cp (a_135 c).out) (cj (cp (a_136 c).out) (cj (cp (a_137 c).out) (cj (cp (a_138 c).out) (cj (cp (a_139 c).out) (cj (cp (a_140 c).out) (cj (cp (a_141 c).out) (cj (cp (a_142 c).out) (cj (cp (a_143 c).out) (cj (cp (a_144 c).out) (cj (cp (a_145 c).out) (cj (cp (a_146 c).out) (cj (cp (a_147 c).out) (cj (cp (a_148 c).out) (cj (cp (a_149 c).out) (cp (a_150 c).out)))))))))))))))))⟩

theorem slice (A : Finset ℕ) (hA : A ⊆ Icc 1 158) (hN : 158 ∈ A) (hbA : 151 ∈ A) (hle : ∀ y ∈ A.erase 158, y ≤ 151) (hcard : A.card = 9) : ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_gap (by decide) (by decide) cut_le St0.verified cert cb_le_N (le_refl _) (fun _ c hst => (reject c).out hst) A hA hN hbA hle hcard
end B151

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro A hA hN hle hcard _ _ _
  by_contra hno
  obtain ⟨b, hb1, hb2, hbA, hmaxb⟩ := OMA.SumDistinct9.second_largest_of_bell (N := 158) (lo8 := 143) (cut8 := 178) (by decide) (by decide +kernel) A hA hN hcard hno
  have hb_le : b ≤ 151 := hle b (Finset.mem_erase.mpr ⟨by omega, hbA⟩)
  interval_cases b
  · exact hno (OMA.SumDistinct9.B143.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B144.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B145.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B146.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B147.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B148.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B149.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B150.slice A hA hN hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B151.slice A hA hN hbA hmaxb hcard)
