import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1

/-! Complete verified core for Double-Exact Gap-Aware Envelope + V9 Truncated Search Engine. -/

namespace OMA.SumDistinct9Fast

open Finset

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

theorem sumDistinct_subset {A B : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hBA : B ⊆ A) (hBM : ∀ x ∈ B, x ≤ M) : Erdos1.IsSumDistinctSet B M := by
  refine ⟨fun x hx => mem_Icc.mpr ⟨(Finset.mem_Icc.mp (h.1 (hBA hx))).1, hBM x hx⟩, ?_⟩
  rintro ⟨S, hS⟩ ⟨T, hT⟩ he
  have e := @h.2 ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hBA)⟩
    ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hBA)⟩ he
  have hST : S = T := congrArg Subtype.val e
  exact Subtype.ext hST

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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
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

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  unfold bell
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def bellExact (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand n j ≤ i ∧ expand n i - i + (i - j) ≤ b then
      f i (b - (i - j)) + f j (i - j)
    else 512) (m - 2^n) (m/2 + 1 - (m - 2^n))

theorem bellExact_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bellExact n m b f ≤ bellExact n m b g := by
  unfold bellExact
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact Nat.add_le_add (h _ _) (h _ _)
  · exact le_rfl

def bellGap (g m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let dlo := expand 8 i - i
    let elo := max (i - j - g) (expand 8 j - j)
    let ehi := min (i - j) (b - dlo)
    if expand 8 j ≤ i ∧ dlo ≤ b ∧ elo ≤ ehi then
      minFrom (fun e => f i (b - e) + f j e) elo (ehi + 1 - elo)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellGap_mono (g m b : ℕ) {f g' : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g' m b) :
    bellGap g m b f ≤ bellGap g m b g' := by
  unfold bellGap
  apply minFrom_mono; intro j; dsimp only; split_ifs
  · exact minFrom_mono _ _ (fun e => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def bellExactMax8 (m N : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    if expand 8 j ≤ i ∧ expand 8 i - i + (i - j) ≤ N then
      (expand 8 i - i) + (expand 8 j - j)
    else 512) (m - 256) (m/2 + 1 - (m - 256))

theorem bellExactMax8_sound {A : Finset ℕ} {N M : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hNA : N ∈ A) (hM : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (m : ℕ) (hm : m ≤ 512) : bellExactMax8 m N ≤ M := by
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUleN : ∀ x ∈ U, x ≤ N := fun x hx => (hM x hx).trans hMN
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, rank_insert hNU]
  have hgiN : i ≤ rank U (t + N) := rank_mono U (by omega)
  have hgN0 : expand 8 i ≤ rank U (t + N) := by simpa [hUcard] using growth U N hUleN (by omega) t
  have hgN1 : expand 8 j ≤ i := by
    have h1 := growth U N hUleN (by omega) (t - N)
    have he : t - (N : ℤ) + (N : ℤ) = t := by ring
    rw [he, hUcard] at h1
    exact h1
  have hwinN : rank A (t + N) ≤ m + N := by rw [← ht]; exact window h t N
  rw [← hUeq, rank_insert hNU] at hwinN
  have heN : t + (N : ℤ) - (N : ℤ) = t := by ring
  rw [heN] at hwinN
  change rank U (t + N) + i ≤ m + N at hwinN
  have hgiM : i ≤ rank U (t + M) := rank_mono U (by omega)
  have hgjM : j ≤ rank U (t - N + M) := rank_mono U (by omega)
  have hgM0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hM (by omega) t
  have hgM1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hM (by omega) (t - N)
  have hwinM : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, rank_insert hNU] at hwinM
  have hshM : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hshM] at hwinM
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinM
  unfold bellExactMax8
  refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
  dsimp only
  have hsub : m - j = i := by omega
  rw [hsub, if_pos ⟨hgN1, by omega⟩]
  omega

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => bell (r + k) m b (envelope r k)

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 8) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t + b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union, card_empty, envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r + P.card := by rw [card_union_of_disjoint hdis, hr, Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union, card_insert_of_notMem haU] at hsize; omega
    have hU : ∀ x ∈ U, x ≤ M := fun x hx =>
      (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t - a)
    let d := rank U (t + M) - i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t - a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t + M by omega)
    have g1 := rank_mono U (show t ≤ t + M - a by omega)
    have eqShift (z : ℕ) : t - a + z = t + z - a := by ring
    rw [eqShift] at h1
    rw [insert_union, rank_insert haU, rank_insert haU] at hwin
    change rank U (t + M) + rank U (t + M - a) ≤ i + j + b at hwin
    change expand (r + P.card) i ≤ rank U (t + M) at h0
    change expand (r + P.card) j ≤ rank U (t + M - a) at h1
    change i ≤ rank U (t + M) at g0
    change i ≤ rank U (t + M - a) at g1
    let L := expand (r + P.card) i - i
    let K := max (i - j) (expand (r + P.card) j - j)
    have hdlo : L ≤ d := by dsimp [L, d]; omega
    have hdhi : d + K ≤ b := by dsimp [d, K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) t d (by
      change rank U (t + M) ≤ i + d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (by omega) (t - a) (b - d) (by
      rw [eqShift]; change rank U (t + M - a) ≤ j + (b - d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union, rank_insert haU, rank_insert haU, card_insert_of_notMem ha]
    change bell (r + P.card) (i + j) b (envelope r P.card) + (i + j) ≤ rank U (t + w) + rank U (t + w - a)
    unfold bell
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L + K ≤ b then minFrom _ L (b - K + 1 - L) else 512) + (i + j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t + w) at e0
    change envelope r P.card j (b - d) + j ≤ rank U (t + w - a) at e1
    omega

def envExact8 (r m b : ℕ) : ℕ :=
  bellExact 7 m b (envelope r (7 - r))

theorem envExact8_sound {U B : Finset ℕ} {r w M : ℕ}
    (hMU : M ∈ U) (hU : ∀ x ∈ U, x ≤ M) (hUcard : U.card = 8)
    (hBU : B ⊆ U.erase M) (hr : B.card = r)
    (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M) (t : ℤ) (b : ℕ)
    (hwin : rank U (t + M) ≤ rank U t + b) :
    envExact8 r (rank U t) b + rank U t ≤ rank U (t + w) := by
  let V := U.erase M
  have hMV : M ∉ V := notMem_erase _ _
  have hUeq : insert M V = U := insert_erase hMU
  have hVcard : V.card = 7 := by rw [card_erase_of_mem hMU, hUcard]
  have hVle : ∀ x ∈ V, x ≤ M := fun x hx => hU x (Finset.mem_of_mem_erase hx)
  let P := V \ B
  have hdis : Disjoint P B := disjoint_sdiff_self_left
  have hPB : P ∪ B = V := sdiff_union_of_subset hBU
  have hPcard : P.card = 7 - r := by rw [card_sdiff_of_subset hBU, hVcard, hr]
  have hPle : ∀ x ∈ P, x ≤ M := fun x hx => hVle x (mem_sdiff.mp hx).1
  let i := rank V t
  let j := rank V (t - M)
  have hji : j ≤ i := rank_mono V (by omega)
  have hi : i ≤ 128 := by simpa [hVcard] using rank_le V t
  have hgi : i ≤ rank V (t + M) := rank_mono V (by omega)
  have hg0 : expand 7 i ≤ rank V (t + M) := by simpa [hVcard] using growth V M hVle (by omega) t
  have hg1 : expand 7 j ≤ i := by
    have h1 := growth V M hVle (by omega) (t - M)
    have he : t - (M : ℤ) + (M : ℤ) = t := by ring
    rw [he, hVcard] at h1
    exact h1
  rw [← hUeq, rank_insert hMV, rank_insert hMV] at hwin ⊢
  have he2 : t + (M : ℤ) - (M : ℤ) = t := by ring
  rw [he2] at hwin
  change rank V (t + M) + i ≤ i + j + b at hwin
  have e0 := envelope_sound P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    t (b - (i - j)) (by rw [hPB]; change rank V (t + M) ≤ i + (b - (i - j)); omega)
  have hshM : t - (M : ℤ) + (M : ℤ) = t := by ring
  have e1 := envelope_sound P B hdis r w M hr hw hwM hPle (by rw [hPB, hVcard]; omega)
    (t - M) (i - j) (by rw [hPB, hshM]; change i ≤ j + (i - j); omega)
  rw [hPB, hPcard] at e0 e1
  have hshw : t - (M : ℤ) + (w : ℤ) = t + (w : ℤ) - (M : ℤ) := by ring
  rw [hshw] at e1
  change envelope r (7 - r) i (b - (i - j)) + i ≤ rank V (t + w) at e0
  change envelope r (7 - r) j (i - j) + j ≤ rank V (t + w - M) at e1
  change bellExact 7 (i + j) b (envelope r (7 - r)) + (i + j) ≤ rank V (t + w) + rank V (t + w - M)
  unfold bellExact
  refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
  dsimp only
  rw [Nat.add_sub_cancel]
  rw [if_pos ⟨hg1, by omega⟩]
  omega

theorem gap_bound_on_subset {A B : Finset ℕ} {N M r m : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M ≤ N)
    (hB : B ⊆ (A.erase N).erase M) (hne : B.Nonempty) (hr : B.card = r)
    (hm : m ≤ 512) :
    bellGap (N - M) m M (envExact8 r) ≤ B.max' hne := by
  obtain ⟨t, ht⟩ := exists_rank h (m := m) (by rw [hc]; exact hm)
  let U := A.erase N
  have hNU : N ∉ U := notMem_erase _ _
  have hUeq : insert N U = A := insert_erase hNA
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hUsd : Erdos1.IsSumDistinctSet U M := sumDistinct_subset h (erase_subset _ _) hMle
  let w := B.max' hne
  have hw : ∀ x ∈ B, x ≤ w := fun x hx => le_max' B x hx
  have hwM : w ≤ M := hMle w (Finset.mem_of_mem_erase (hB (max'_mem B hne)))
  let i := rank U t
  let j := rank U (t - N)
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 256 := by simpa [hUcard] using rank_le U t
  have hij : i + j = m := by rw [← ht, ← hUeq, rank_insert hNU]
  have hgi : i ≤ rank U (t + M) := rank_mono U (by omega)
  have hg0 : expand 8 i ≤ rank U (t + M) := by simpa [hUcard] using growth U M hMle (by omega) t
  have hg1 : expand 8 j ≤ rank U (t - N + M) := by simpa [hUcard] using growth U M hMle (by omega) (t - N)
  have hmono : rank U (t - N + M) ≤ i := rank_mono U (by omega)
  have hwinG : i ≤ rank U (t - N + M) + (N - M) := by
    have hw' := window hUsd (t - N + M) (N - M)
    have hadd : t - (N : ℤ) + (M : ℤ) + ((N - M : ℕ) : ℤ) = t := by omega
    rwa [hadd] at hw'
  have hwinA : rank A (t + M) ≤ m + M := by rw [← ht]; exact window h t M
  rw [← hUeq, rank_insert hNU] at hwinA
  have hsh : t + (M : ℤ) - (N : ℤ) = t - (N : ℤ) + (M : ℤ) := by ring
  rw [hsh] at hwinA
  change rank U (t + M) + rank U (t - N + M) ≤ m + M at hwinA
  let e := rank U (t - N + M) - j
  have hje : j ≤ rank U (t - N + M) := rank_mono U (by omega)
  have helo : max (i - j - (N - M)) (expand 8 j - j) ≤ e := by dsimp [e]; omega
  have hehi : e ≤ min (i - j) (M - (expand 8 i - i)) := by dsimp [e]; omega
  have e0 := envExact8_sound hMA hMle hUcard hB hr hw hwM t (M - e) (by
    change rank U (t + M) ≤ i + (M - e); dsimp [e]; omega)
  have e1 := envExact8_sound hMA hMle hUcard hB hr hw hwM (t - N) e (by
    change rank U (t - N + M) ≤ j + e; dsimp [e]; omega)
  have hshw : t - (N : ℤ) + (w : ℤ) = t + (w : ℤ) - (N : ℤ) := by ring
  rw [hshw] at e1
  change envExact8 r i (M - e) + i ≤ rank U (t + w) at e0
  change envExact8 r j e + j ≤ rank U (t + w - N) at e1
  have hwinW : rank A (t + w) ≤ m + w := by rw [← ht]; exact window h t w
  rw [← hUeq, rank_insert hNU] at hwinW
  change rank U (t + w) + rank U (t + w - N) ≤ m + w at hwinW
  have hstep : bellGap (N - M) m M (envExact8 r) ≤ envExact8 r i (M - e) + envExact8 r j e := by
    unfold bellGap
    refine (minFrom_le _ _ _ j (by omega) (by omega)).trans ?_
    dsimp only
    have hsub : m - j = i := by omega
    rw [hsub, if_pos ⟨hg1.trans hmono, by omega, helo.trans hehi⟩]
    exact minFrom_le _ _ _ e helo (by omega)
  omega

-- ==================== CERTIFIED STAGE TABLES ====================

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (rowOK s f) s.2.1

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn; exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec h hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b - lo) (by omega)
    by_cases hz : digit v (2+(b-lo)) = 0
    · rw [hz]; omega
    · simp only [beq_iff_eq, if_neg hz, decide_eq_true_eq] at cell
      rwa [show lo + (b - lo) = b by omega] at cell
  · omega

def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => expand r m - m
  | k+1, m, b => lookup (st r (k+1)) m b

theorem certified_le_envelope (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :
    ∀ k, (∀ j, j < k → verifyStage (st r (j+1)) (fun m b => bell (r+j) m b (certified st r j)) = true) →
    ∀ m b, certified st r k m b ≤ envelope r k m b := by
  intro k
  induction k with
  | zero => intro _ m b; exact le_rfl
  | succ k ih =>
    intro hv m b
    have hk := hv k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hv j (Nat.lt_succ_of_lt hj))
    exact (lookup_le hk m b).trans (bell_mono (r + k) m b hprev)

theorem certified_exact8_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (hinner : ∀ j, j < 7 - r → verifyStage (st r (j+1)) (fun m b => bell (r+j) m b (certified st r j)) = true)
    (hexact : verifyStage (st r (8 - r)) (fun m b => bellExact 7 m b (certified st r (7 - r))) = true)
    (m b : ℕ) :
    lookup (st r (8 - r)) m b ≤ envExact8 r m b := by
  exact (lookup_le hexact m b).trans (bellExact_mono 7 m b (certified_le_envelope st r (7 - r) hinner))

-- ==================== V9 TRUNCATED SEARCH ENGINE (160 / 320 / 480) ====================

def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)
def F0 : Nat := FZ 1450
def maskPow (w : Nat) : Nat := Nat.sub (Nat.pow 2 w) 1
def MASK482 : Nat := maskPow 482
def MASK802 : Nat := maskPow 802
theorem MASK482_eq : MASK482 = maskPow 482 := rfl
theorem MASK802_eq : MASK802 = maskPow 802 := rfl
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k2V9 (l1 cand2 W2 : Nat) (k : Bool) : Bool :=
  pickK (fun q2 k' =>
    Nat.rec (motive := fun _ => Bool) k' (fun _ _ => true)
      (Nat.land (Nat.shiftRight (fcommon W2 q2) 160) (Nat.sub q2 l1)))
    160 cand2 k

noncomputable def k3V9 (l1 l2 l3 p W3 : Nat) (k : Bool) : Bool :=
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  Nat.rec (motive := fun _ => Bool) k
    (fun m1 _ =>
      let b2 := Nat.land b1 m1
      Nat.rec (motive := fun _ => Bool) k
        (fun m2 _ =>
          pickK (fun q3 k' =>
            let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
            Nat.rec (motive := fun _ => Bool) k'
              (fun mo _ =>
                let cand2 := Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)
                Nat.rec (motive := fun _ => Bool) k'
                  (fun _ _ => k2V9 l1 cand2 (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
                  cand2)
              ok1)
            160 (Nat.land (Nat.land b2 m2) (Nat.sub p l3)) k)
        b2)
    b1

noncomputable def k4V9 (l1 l2 l3 l4 p F : Nat) (k : Bool) : Bool :=
  pickK (fun q4 k' => k3V9 l1 l2 l3 q4 (Nat.land (Nat.shiftRight (fcommon F q4) 1130) MASK802) k')
    160 (fopts l4 p F) k

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k5V9 (l1 l2 l3 l4 l5 : Nat) := levelK (k4V9 l1 l2 l3 l4) l5
noncomputable def k6V9 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5V9 l1 l2 l3 l4 l5) l6
noncomputable def k7V9 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6V9 l1 l2 l3 l4 l5 l6) l7

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k = q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i => left; rw [Nat.testBit_succ] at hi ⊢; rwa [show (b+1)/2 = b/2 by omega] at hi
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left; rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]; exact h1
        · right; rw [pow_succ]; omega

theorem clear_lsb_gt (b : ℕ) : ∀ i j, i < j → (b+1).testBit i = true → (b+1).testBit j = true →
    ((b+1) &&& b).testBit j = true := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i j hij hi hj
    rcases Nat.even_or_odd' b with ⟨h, hb | hb⟩
    · have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k => rw [Nat.testBit_succ, Nat.testBit_succ, show (b+1)/2 = b/2 by omega]; simp
      rw [e]
      cases j with
      | zero => omega
      | succ j => rw [Nat.testBit_succ] at hj ⊢; rwa [show (b+1)/2 = b/2 by omega] at hj
    · have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases k with
        | zero => simp [Nat.testBit_zero]; omega
        | succ k =>
          rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega, show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega, Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          rw [Nat.testBit_succ, show (b+1)/2 = h+1 by omega] at hi hj
          rw [Nat.testBit_succ, show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact ih h (by omega) i j (by omega) hi hj

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits; cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ, ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero => intro bits k hb; cases bits with | zero => simp at hb | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

def FreeSoundAt (c lo hi : ℕ) (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, c - lo ≤ n → n ≤ c + hi → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = c + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ, mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1, Nat.mul_sub, mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *; generalize (2:ℕ)^c = x at *; omega
  rw [e, Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h <;> simp only [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hb <;> omega

theorem free_empty : FreeSoundAt 1450 1450 1450 ∅ F0 := by
  intro n _ hn hb
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅, Subset.rfl, ∅, Subset.rfl, ?_⟩
  simp only [sum_empty, Nat.add_zero]; omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le]

theorem free_insert_at {c lo hi a : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : FreeSoundAt c lo hi P F) (ha : a ∉ P) (hlo : a ≤ lo) (hhi : a ≤ hi) (hc : lo ≤ c) :
    FreeSoundAt c (lo - a) (hi - a) (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle, decide_true, Bool.true_and, Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S, hS, T, hT, he⟩ := h n (by omega) (by omega) hb
    exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
  · obtain ⟨S, hS, T, hT, he⟩ := h (n - a) (by omega) (by omega) hb
    refine ⟨insert a S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']; omega
  · obtain ⟨S, hS, T, hT, he⟩ := h (a + n) (by omega) (by omega) hb
    refine ⟨S, hS.trans (subset_insert _ _), insert a T, insert_subset_insert _ hT, ?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']; omega

theorem free_crop {c lo hi c' lo' hi' shift w mask : ℕ} {P : Finset ℕ} {F : ℕ}
    (h : FreeSoundAt c lo hi P F) (hsh : c' + shift = c) (hlo' : lo' ≤ lo) (hhi' : hi' ≤ hi)
    (hlo_c : lo' ≤ c') (hw : c' + hi' < w) (hm : mask = maskPow w) :
    FreeSoundAt c' lo' hi' P (Nat.land (Nat.shiftRight F shift) mask) := by
  subst hm
  intro n h1 h2 hb
  have hmask : (2^w - 1).testBit n = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp; omega
  have hbit : (Nat.land (Nat.shiftRight F shift) (maskPow w)).testBit n =
      F.testBit (shift + n) := by
    change ((F >>> shift) &&& (2^w - 1)).testBit n = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  rw [hbit] at hb
  obtain ⟨S, hS, T, hT, he⟩ := h (shift + n) (by omega) (by omega) hb
  exact ⟨S, hS, T, hT, by omega⟩

theorem opts_bit_at {c lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (c + x) = true) :
    (Nat.land (Nat.shiftRight F c) (Nat.sub (Nat.pow 2 hi) (Nat.pow 2 lo))).testBit x = true := by
  change ((F >>> c) &&& (2^hi - 2^lo)).testBit x = true
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi - lo) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
  rw [e2, Nat.testBit_and, Nat.testBit_shiftRight, hf, Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem free_allowed_at {A P : Finset ℕ} {N c lo hi F x : ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hP : P ⊆ A) (hF : FreeSoundAt c lo hi P F)
    (hxP : x ∉ P) (hxA : x ∈ A) (hxhi : x ≤ hi) :
    F.testBit (c + x) = true := by
  by_contra hb
  obtain ⟨S, hS, T, hT, he⟩ := hF (c + x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA, hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']; omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S, mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T, mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

def Ctx (A : Finset ℕ) (N M : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧ M < N ∧
    ∀ (B : Finset ℕ), B ⊆ (A.erase N).erase M → ∀ hne : B.Nonempty, B.card ≤ 7 → bd B.card ≤ B.max' hne

def St (A : Finset ℕ) (N M j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ P.card = 9 - j ∧ B ⊆ (A.erase N).erase M ∧ P ⊆ A ∧ Disjoint B P ∧
    FreeSoundAt 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) P F ∧
    hi ≤ 160 ∧ ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j hi F : ℕ}
    (hj : j + 1 ≤ 7) (h : St A N M (j + 1) hi F) :
    ∃ a, bd (j + 1) ≤ a ∧ a < hi ∧ F.testBit (1450 + a) = true ∧
      St A N M j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (Finset.mem_of_mem_erase (hBA haB))
  have halt : a < hi := hlt a haB
  have habd : bd (j + 1) ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    free_allowed_at c.1 hPA hF haP haA (by omega)
  have hF' : FreeSoundAt 1450 (1450 - (9 - j) * 160) (1450 - (9 - j) * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := free_insert_at hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨a, habd, halt, hbit, B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]; rfl
  · rw [card_insert_of_notMem haP, hPcard]; omega
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (Finset.mem_erase.mp hx).1
      (disjoint_left.mp hdis (Finset.mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1

theorem k2V9_mono (l1 cand2 W2 : ℕ) : k2V9 l1 cand2 W2 true = true := by
  unfold k2V9
  exact pickK_true (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q l1) <;> rfl) _ _

theorem k2V9_complete {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W2 cand2 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 2)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : FreeSoundAt 160 160 320 P W2) (hlt : ∀ x ∈ B, x < hi)
    (hne : B.Nonempty) (hcand : cand2.testBit (B.max' hne) = true) (k : Bool) :
    k2V9 (Nat.pow 2 (bd 1)) cand2 W2 k = true := by
  let a2 := B.max' hne
  have ha2B : a2 ∈ B := max'_mem B hne
  have ha2P : a2 ∉ P := disjoint_left.mp hdis ha2B
  have ha2A : a2 ∈ A := mem_of_mem_erase (Finset.mem_of_mem_erase (hBA ha2B))
  have ha2lt : a2 < hi := hlt a2 ha2B
  let B1 := B.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B, hcard]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B1
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B a1 ha1B) (Finset.mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans hBA) hB1ne (by omega); rwa [hB1card] at this
  have ha1P' : a1 ∉ insert a2 P := by
    intro hm; rcases mem_insert.mp hm with h | hp
    · omega
    · exact disjoint_left.mp hdis ha1B hp
  have ha1A : a1 ∈ A := mem_of_mem_erase (Finset.mem_of_mem_erase (hBA ha1B))
  have hF' : FreeSoundAt 160 (160 - a2) (320 - a2) (insert a2 P) (fcommon W2 (2^a2)) :=
    free_insert_at hF ha2P (by omega) (by omega) (by omega)
  have hbit : (fcommon W2 (2^a2)).testBit (160 + a1) = true :=
    free_allowed_at c.1 (insert_subset_iff.mpr ⟨ha2A, hPA⟩) hF' ha1P' ha1A (by omega)
  have hopts : (Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1)))).testBit a1 = true :=
    opts_bit_at ha1bd ha1lt hbit
  unfold k2V9
  refine pickK_complete (fun q => by cases Nat.land (Nat.shiftRight (fcommon W2 q) 160) (Nat.sub q (Nat.pow 2 (bd 1))) <;> rfl) ?_ _ _ _ hcand
  intro k'
  cases he : Nat.land (Nat.shiftRight (fcommon W2 (Nat.pow 2 a2)) 160) (Nat.sub (Nat.pow 2 a2) (Nat.pow 2 (bd 1))) with
  | zero => rw [he] at hopts; simp at hopts
  | succ m => rfl

theorem k3V9_mono (l1 l2 l3 p W3 : ℕ) : k3V9 l1 l2 l3 p W3 true = true := by
  unfold k3V9
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  let b1 := Nat.land (Nat.shiftRight U3 160) (Nat.sub p l1)
  change Nat.rec (motive := fun _ => Bool) true (fun m1 _ =>
    Nat.rec (motive := fun _ => Bool) true (fun m2 _ =>
      pickK (fun q3 k' =>
        let ok1 := Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1)
        Nat.rec (motive := fun _ => Bool) k' (fun mo _ =>
          Nat.rec (motive := fun _ => Bool) k'
            (fun _ _ => k2V9 l1 (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2)) (Nat.land (Nat.shiftRight (fcommon W3 q3) 160) MASK482) k')
            (Nat.land (Nat.land ok1 mo) (Nat.sub q3 l2))) ok1)
        160 (Nat.land (Nat.land (Nat.land b1 m1) m2) (Nat.sub p l3)) true)
      (Nat.land b1 m1)) b1 = true
  cases hb1 : b1 with
  | zero => rfl
  | succ m1 =>
    dsimp only
    cases hb2 : Nat.land (m1 + 1) m1 with
    | zero => rfl
    | succ m2 =>
      dsimp only
      refine pickK_true (fun q3 => ?_) _ _
      cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 l1) with
      | zero => rfl
      | succ mo =>
        dsimp only
        cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 l2) with
        | zero => rfl
        | succ mc => exact k2V9_mono _ _ _

theorem k3V9_complete {A B P : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    {hi W3 : ℕ} (hhi : hi ≤ 160) (hcard : B.card = 3)
    (hBA : B ⊆ (A.erase N).erase M) (hPA : P ⊆ A) (hdis : Disjoint B P)
    (hF : FreeSoundAt 320 320 480 P W3) (hlt : ∀ x ∈ B, x < hi) (k : Bool) :
    k3V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 hi) W3 k = true := by
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a3 := B.max' hne
  have ha3B : a3 ∈ B := max'_mem B hne
  have ha3P : a3 ∉ P := disjoint_left.mp hdis ha3B
  have ha3A : a3 ∈ A := mem_of_mem_erase (Finset.mem_of_mem_erase (hBA ha3B))
  have ha3lt : a3 < hi := hlt a3 ha3B
  have ha3bd : bd 3 ≤ a3 := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  let B2 := B.erase a3
  have hB2card : B2.card = 2 := by rw [card_erase_of_mem ha3B, hcard]
  have hB2ne : B2.Nonempty := card_pos.mp (by omega)
  let a2 := B2.max' hB2ne
  have ha2B2 : a2 ∈ B2 := max'_mem B2 hB2ne
  have ha2B : a2 ∈ B := mem_of_mem_erase ha2B2
  have ha2lt : a2 < a3 := lt_of_le_of_ne (le_max' B a2 ha2B) (Finset.mem_erase.mp ha2B2).1
  have ha2bd : bd 2 ≤ a2 := by
    have := c.2.2.2.2 B2 ((erase_subset _ _).trans hBA) hB2ne (by omega); rwa [hB2card] at this
  let B1 := B2.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B2, hB2card]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B2 : a1 ∈ B2 := mem_of_mem_erase ha1B1
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B2
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B2 a1 ha1B2) (Finset.mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans ((erase_subset _ _).trans hBA)) hB1ne (by omega)
    rwa [hB1card] at this
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  have hU3 : FreeSoundAt 160 160 320 P U3 :=
    free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK482_eq
  have hb1_a1 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a1 = true :=
    opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha1B) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hBA ha1B))) (by omega))
  have hb1_a2 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a2 = true :=
    opts_bit_at (by omega) (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha2B) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hBA ha2B))) (by omega))
  have hb1_a3 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a3 = true :=
    opts_bit_at (by omega) ha3lt (free_allowed_at c.1 hPA hU3 ha3P ha3A (by omega))
  unfold k3V9; dsimp only
  change Nat.rec (motive := fun _ => Bool) k _ (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))) = true
  cases hb1eq : Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1))) with
  | zero => rw [hb1eq] at hb1_a1; simp at hb1_a1
  | succ m1 =>
    dsimp only
    rw [hb1eq] at hb1_a1 hb1_a2 hb1_a3
    have hb2_a2 : (Nat.land (m1 + 1) m1).testBit a2 = true := clear_lsb_gt m1 a1 a2 ha1lt hb1_a1 hb1_a2
    have hb2_a3 : (Nat.land (m1 + 1) m1).testBit a3 = true := clear_lsb_gt m1 a1 a3 (by omega) hb1_a1 hb1_a3
    cases hb2eq : Nat.land (m1 + 1) m1 with
    | zero => rw [hb2eq] at hb2_a2; simp at hb2_a2
    | succ m2 =>
      dsimp only
      rw [hb2eq] at hb2_a2 hb2_a3
      have hb3_a3 : ((m2 + 1) &&& m2).testBit a3 = true := clear_lsb_gt m2 a2 a3 ha2lt hb2_a2 hb2_a3
      have hmask3 : (2^hi - 2^(bd 3)).testBit a3 = true := by
        have e2 : 2^hi - 2^(bd 3) = 2^(bd 3) * (2^(hi - bd 3) - 1) := by
          rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
        rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
      have hcand3 : (Nat.land (Nat.land (m2 + 1) m2) (Nat.sub (2^hi) (2^(bd 3)))).testBit a3 = true := by
        change (((m2 + 1) &&& m2) &&& (2^hi - 2^(bd 3))).testBit a3 = true
        rw [Nat.testBit_and, hb3_a3, hmask3]; rfl
      refine pickK_complete (fun q3 => ?_) ?_ _ _ _ hcand3
      · cases hok1 : Nat.land (Nat.shiftRight (fcommon U3 q3) 160) (Nat.sub q3 (Nat.pow 2 (bd 1))) with
        | zero => rfl
        | succ mo =>
          dsimp only
          cases hcand2 : Nat.land (Nat.land (mo + 1) mo) (Nat.sub q3 (Nat.pow 2 (bd 2))) with
          | zero => rfl
          | succ _ => exact k2V9_mono _ _ _
      · intro k'
        have hU3' : FreeSoundAt 160 (160 - a3) (320 - a3) (insert a3 P) (fcommon U3 (2^a3)) :=
          free_insert_at hU3 ha3P (by omega) (by omega) (by omega)
        have hPA' : insert a3 P ⊆ A := insert_subset_iff.mpr ⟨ha3A, hPA⟩
        have hok1_a1 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a1 = true :=
          opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha1B hp) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hBA ha1B))) (by omega))
        have hok1_a2 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a2 = true :=
          opts_bit_at (by omega) ha2lt (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha2B hp) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hBA ha2B))) (by omega))
        cases hok1eq : Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1))) with
        | zero => rw [hok1eq] at hok1_a1; simp at hok1_a1
        | succ mo =>
          dsimp only
          rw [hok1eq] at hok1_a1 hok1_a2
          have hok2_a2 : ((mo + 1) &&& mo).testBit a2 = true := clear_lsb_gt mo a1 a2 ha1lt hok1_a1 hok1_a2
          have hmask2 : (2^a3 - 2^(bd 2)).testBit a2 = true := by
            have e2 : 2^a3 - 2^(bd 2) = 2^(bd 2) * (2^(a3 - bd 2) - 1) := by
              rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
            rw [e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]; simp; omega
          have hcand2_a2 : (Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2)))).testBit a2 = true := by
            change (((mo + 1) &&& mo) &&& (2^a3 - 2^(bd 2))).testBit a2 = true
            rw [Nat.testBit_and, hok2_a2, hmask2]; rfl
          cases hcand2eq : Nat.land (Nat.land (mo + 1) mo) (Nat.sub (2^a3) (2^(bd 2))) with
          | zero => rw [hcand2eq] at hcand2_a2; simp at hcand2_a2
          | succ mc =>
            dsimp only
            rw [← hcand2eq]
            have hW3' : FreeSoundAt 320 (320 - a3) (480 - a3) (insert a3 P) (fcommon W3 (2^a3)) :=
              free_insert_at hF ha3P (by omega) (by omega) (by omega)
            have hW2 : FreeSoundAt 160 160 320 (insert a3 P) (Nat.land (Nat.shiftRight (fcommon W3 (2^a3)) 160) MASK482) :=
              free_crop hW3' (by omega) (by omega) (by omega) (by omega) (by omega) MASK482_eq
            refine k2V9_complete c (hi := a3) (by omega) hB2card ((erase_subset _ _).trans hBA) hPA' ?_ hW2 ?_ hB2ne hcand2_a2 k'
            · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (Finset.mem_erase.mp hx).1
                (disjoint_left.mp hdis (Finset.mem_of_mem_erase hx))
            · intro x hx; exact lt_of_le_of_ne (le_max' B x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1

def Complete (A : Finset ℕ) (N M j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A N M j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem k4V9_mono (l1 l2 l3 l4 : ℕ) : Mono (k4V9 l1 l2 l3 l4) :=
  fun _ _ => pickK_true (fun _ => k3V9_mono _ _ _ _ _) _ _

theorem k4V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 4 (k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := st_step c (by decide) h
  unfold k4V9
  refine pickK_complete (fun _ => k3V9_mono _ _ _ _ _) ?_ _ _ _ (opts_bit_at h1 h2 hf)
  intro k'
  have hW3 : FreeSoundAt 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
    free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK802_eq
  exact k3V9_complete c ha160 hBcard hBA hPA hdis hW3 hlt k'

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

theorem range_true {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450 + a) = true) (hst : St A N M j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (opts_bit_at h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {j : ℕ}
    (hj : j + 1 ≤ 7) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A N M j nxt) (hm : Mono nxt) :
    Complete A N M (j + 1) (levelK nxt (Nat.pow 2 (bd (j + 1)))) := by
  intro hi F h k
  obtain ⟨a, h1, h2, hf, hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k5V9_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5V9 l1 l2 l3 l4 l5) := level_mono (k4V9_mono _ _ _ _) l5
theorem k6V9_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6V9 l1 l2 l3 l4 l5 l6) := level_mono (k5V9_mono _ _ _ _ _) l6
theorem k7V9_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7V9 l1 l2 l3 l4 l5 l6 l7) := level_mono (k6V9_mono _ _ _ _ _ _) l7

theorem k5V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 5 (k5V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4V9_complete c) (k4V9_mono _ _ _ _)

theorem k6V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 6 (k6V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5V9_complete c) (k5V9_mono _ _ _ _ _)

theorem k7V9_complete {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) :
    Complete A N M 7 (k7V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6)) (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6V9_complete c) (k6V9_mono _ _ _ _ _ _)

theorem st_start_NM {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) :
    St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (Finset.mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : FreeSoundAt 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using free_insert_at free_empty (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : FreeSoundAt 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := free_insert_at hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, by omega, ?_⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (Finset.mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 rfl
  · intro x hx
    exact lt_of_le_of_ne (hMle x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1

/-- Build Ctx A N M bd from verified exact8 table and per-r cuts for fixed (N, M)! -/
theorem mk_ctx {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (h : Erdos1.IsSumDistinctSet A N) (hc : A.card = 9) (hN160 : N ≤ 160)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r)))) :
    Ctx A N M bd := by
  refine ⟨h, hc, hN160, hMN, ?_⟩
  intro B hB hne hB7
  have hr1 : 1 ≤ B.card := card_pos.mpr hne
  have h1 := hbd B.card hr1 hB7
  have h2 := bellGap_mono (N - M) (cut B.card) M (hex8 B.card hr1 hB7)
  have h3 := gap_bound_on_subset h hc hNA hMA hMle (by omega) hB hne rfl (hcut B.card hr1 hB7)
  exact h1.trans (h2.trans h3)

/-- Turn a search refutation for fixed N, M into a collision theorem for A! -/
theorem slice_refute {A : Finset ℕ} {N M : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 M (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM c hNA hMA hMle)

/-- General R-lemma for disposing of a range [lo, hi) at level j (j = 4, 5, 6)! -/
theorem R_range {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi a F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M j a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true hc hm h1 h2 hf hst false))

/-- General R-lemma for disposing of a range [lo, hi) at level 3 (inside k4V9)! -/
theorem R3_range {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi a F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450 + a) = true)
    (hst : St A N M 3 a (fcommon F (Nat.pow 2 a))) : False := by
  obtain ⟨B, P, hBcard, _, hBA, hPA, hdis, hF, ha160, hlt⟩ := hst
  have ht : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = true := by
    unfold k4V9
    refine pickK_complete (fun _ => k3V9_mono _ _ _ _ _) ?_ _ _ _ (opts_bit_at h1 h2 hf)
    intro k'
    have hW3 : FreeSoundAt 320 320 480 P (Nat.land (Nat.shiftRight (fcommon F (2^a)) 1130) MASK802) :=
      free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK802_eq
    exact k3V9_complete c ha160 hBcard hBA hPA hdis hW3 hlt k'
  exact Bool.false_ne_true (hch.symm.trans ht)

theorem rowOK_lt {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ} {m : ℕ} (hm : m < s.1) :
    rowOK s f m = true := by
  unfold rowOK stageRow
  rw [if_pos hm]; rfl

theorem every_lt_start (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) :
    every (rowOK s f) s.1 = true :=
  every_intro fun _ hi => rowOK_lt hi

theorem erase_le_pred {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    ∀ y ∈ A.erase N, y ≤ N - 1 := fun y hy => by
  have h1 := (Finset.mem_Icc.mp (hA (Finset.mem_of_mem_erase hy))).2
  have h2 := (Finset.mem_erase.mp hy).1
  omega

theorem by_max2 {A : Finset ℕ} {N lo hi : ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hc : A.card = 9)
    (hlo : lo ≤ bellExactMax8 178 N ∨ ∃ y ∈ A.erase N, lo ≤ y)
    (hhi : ∀ y ∈ A.erase N, y ≤ hi)
    (hcase : ∀ M, lo ≤ M → M < hi + 1 → M < N → M ∈ A.erase N → (∀ y ∈ A.erase N, y ≤ M) →
      ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have hne : (A.erase N).Nonempty := card_pos.mp (by rw [card_erase_of_mem hNA, hc]; omega)
  let M := (A.erase N).max' hne
  have hMA : M ∈ A.erase N := max'_mem _ hne
  have hMle : ∀ y ∈ A.erase N, y ≤ M := fun y hy => le_max' _ y hy
  have hMN : M < N := lt_of_le_of_ne (Finset.mem_Icc.mp (hA (Finset.mem_of_mem_erase hMA))).2 (Finset.mem_erase.mp hMA).1
  have hMhi : M ≤ hi := hhi M hMA
  have hMlo : lo ≤ M := by
    rcases hlo with hbell | ⟨y, hy, hylo⟩
    · exact hbell.trans (bellExactMax8_sound hsd hc hNA hMle (by omega) 178 (by omega))
    · exact hylo.trans (hMle y hy)
  exact hno (hcase M hMlo (by omega) hMN hMA hMle)

theorem split_range {P : ℕ → Prop} {lo mid hi : ℕ}
    (h1 : ∀ a, lo ≤ a → a < mid → P a) (h2 : ∀ a, mid ≤ a → a < hi → P a) :
    ∀ a, lo ≤ a → a < hi → P a := fun a hlo hhi =>
  if h : a < mid then h1 a hlo h else h2 a (Nat.le_of_not_lt h) hhi

theorem single_M {P : ℕ → Prop} {k : ℕ} (hk : P k) :
    ∀ M, k ≤ M → M < k + 1 → P M := fun M h1 h2 => by
  have heq : M = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq; exact hk

theorem empty_range {P : ℕ → Prop} {lo hi : ℕ} (h : hi ≤ lo) :
    ∀ a, lo ≤ a → a < hi → P a := fun _ h1 h2 => False.elim (by omega)

theorem R_range_all {A : Finset ℕ} {N M j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A N M j nxt) (hm : Mono nxt) {lo hi F : ℕ}
    (hch : levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M j a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R_range hc hm hch h1 h2 hf hst

theorem R3_range_all {A : Finset ℕ} {N M : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd) {lo hi F : ℕ}
    (hch : k4V9 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3)) (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false) :
    ∀ a, lo ≤ a → a < hi → F.testBit (1450 + a) = true →
      St A N M 3 a (fcommon F (Nat.pow 2 a)) → False :=
  fun _ h1 h2 hf hst => R3_range c hch h1 h2 hf hst

theorem single_step {A : Finset ℕ} {N M j k F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hj : j + 1 ≤ 7)
    (hsub : ∀ a, bd (j + 1) ≤ a → a < k → (fcommon F (Nat.pow 2 k)).testBit (1450 + a) = true →
      St A N M j a (fcommon (fcommon F (Nat.pow 2 k)) (Nat.pow 2 a)) → False) :
    ∀ a, k ≤ a → a < k + 1 → F.testBit (1450 + a) = true →
      St A N M (j + 1) a (fcommon F (Nat.pow 2 a)) → False := by
  intro a h1 h2 _ hst
  have heq : a = k := Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1
  subst heq
  obtain ⟨b, hb1, hb2, hbf, hbst⟩ := st_step c hj hst
  exact hsub b hb1 hb2 hbf hbst

theorem start_range {A : Finset ℕ} {N M hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hsub : ∀ a, bd 7 ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro hst
  obtain ⟨a, ha1, ha2, haf, hast⟩ := st_step c (by decide) hst
  exact hsub a ha1 ha2 haf hast

theorem st_start_NM_hi {A : Finset ℕ} {N M hi7 : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hhi : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7) :
    St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M)) := by
  have hN160 : N ≤ 160 := c.2.2.1
  have hMNlt : M < N := c.2.2.2.1
  let B := (A.erase N).erase M
  let P : Finset ℕ := insert M {N}
  have hMN : M ≠ N := (Finset.mem_erase.mp hMA).1
  have hMnot : M ∉ ({N} : Finset ℕ) := by simp [hMN]
  have hF1 : FreeSoundAt 1450 (1450 - N) (1450 - N) {N} (fcommon F0 (2^N)) := by
    simpa using free_insert_at free_empty (notMem_empty N) (by omega) (by omega) (by omega)
  have hF2 : FreeSoundAt 1450 (1450 - 2 * 160) (1450 - 2 * 160) P (fcommon (fcommon F0 (2^N)) (2^M)) := by
    have h0 := free_insert_at hF1 hMnot (by omega) (by omega) (by omega)
    intro n h1 h2 hb
    exact h0 n (by omega) (by omega) hb
  refine ⟨B, P, ?_, ?_, Subset.rfl, ?_, ?_, hF2, hhi, hBle⟩
  · rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  · rw [card_insert_of_notMem hMnot, card_singleton]
  · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hMA, singleton_subset_iff.mpr hNA⟩
  · refine disjoint_left.mpr fun x hx hp => ?_
    rcases mem_insert.mp hp with rfl | hN
    · exact (Finset.mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1 rfl

theorem slice_refute_hi {A : Finset ℕ} {N M hi7 : ℕ} {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bd : ℕ → ℕ}
    (hA : A ⊆ Icc 1 N) (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hMle : ∀ x ∈ A.erase N, x ≤ M)
    (hc : A.card = 9) (hN160 : N ≤ 160) (hMN : M < N) (hhi7 : hi7 ≤ 160)
    (hBle : ∀ x ∈ (A.erase N).erase M, x < hi7)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hex8 : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (st r (8 - r)) m b ≤ envExact8 r m b)
    (hbd : ∀ r, 1 ≤ r → r ≤ 7 → bd r ≤ bellGap (N - M) (cut r) M (lookup (st r (8 - r))))
    (hrej : Ctx A N M bd → ¬ St A N M 7 hi7 (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 M))) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A N := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, mem_powerset.mp hS, T, mem_powerset.mp hT, hne, heq⟩
  have c := mk_ctx hsd hc hN160 hNA hMA hMle hMN hcut hex8 hbd
  exact hrej c (st_start_NM_hi c hNA hMA hhi7 hBle)

theorem start_range_lo {A : Finset ℕ} {N M lo7 hi7 F : ℕ} {bd : ℕ → ℕ} (c : Ctx A N M bd)
    (hNA : N ∈ A) (hMA : M ∈ A.erase N) (hlo : ∃ y ∈ (A.erase N).erase M, lo7 ≤ y)
    (hsub : ∀ a, max lo7 (bd 7) ≤ a → a < hi7 → F.testBit (1450 + a) = true →
      St A N M 6 a (fcommon F (Nat.pow 2 a)) → False) :
    ¬ St A N M 7 hi7 F := by
  intro h
  obtain ⟨B, P, hcard, hPcard, hBA, hPA, hdis, hF, hhi160, hlt⟩ := h
  have hBcard : ((A.erase N).erase M).card = 7 := by
    rw [card_erase_of_mem hMA, card_erase_of_mem hNA, c.2.1]
  have hBeq : B = (A.erase N).erase M := eq_of_subset_of_card_le hBA (by omega)
  obtain ⟨y, hy, hylo⟩ := hlo
  have hne : B.Nonempty := card_pos.mp (by omega)
  let a := B.max' hne
  have haB : a ∈ B := max'_mem B hne
  have haP : a ∉ P := disjoint_left.mp hdis haB
  have haA : a ∈ A := mem_of_mem_erase (Finset.mem_of_mem_erase (hBA haB))
  have halt : a < hi7 := hlt a haB
  have halo : lo7 ≤ a := hylo.trans (le_max' B y (hBeq ▸ hy))
  have habd : bd 7 ≤ a := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  have hbit : F.testBit (1450 + a) = true :=
    free_allowed_at c.1 hPA hF haP haA (by omega)
  have hF' : FreeSoundAt 1450 (1450 - 3 * 160) (1450 - 3 * 160) (insert a P) (fcommon F (2^a)) := by
    have h0 := free_insert_at hF haP (by omega) (by omega) (by omega)
    intro n h1 h2 hb; exact h0 n (by omega) (by omega) hb
  refine hsub a (max_le halo habd) halt hbit ⟨B.erase a, insert a P, ?_, ?_, (erase_subset _ _).trans hBA,
    insert_subset_iff.mpr ⟨haA, hPA⟩, ?_, hF', by omega, ?_⟩
  · rw [card_erase_of_mem haB, hcard]
  · rw [card_insert_of_notMem haP, hPcard]
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (Finset.mem_erase.mp hx).1
      (disjoint_left.mp hdis (Finset.mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (Finset.mem_of_mem_erase hx)) (Finset.mem_erase.mp hx).1

end OMA.SumDistinct9Fast

namespace OMA.SumDistinct9Fast
open Finset


-- ==================== CERTIFIED DOUBLE-EXACT TABLES ====================

def st_1_1 : ℕ × ℕ × ℕ × ℕ := (0, 2, 1240, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
def st_1_2 : ℕ × ℕ × ℕ × ℕ := (0, 2, 1240, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
def st_1_3 : ℕ × ℕ × ℕ × ℕ := (0, 2, 1240, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
def st_1_4 : ℕ × ℕ × ℕ × ℕ := (0, 2, 1240, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
def st_1_5 : ℕ × ℕ × ℕ × ℕ := (0, 2, 1240, 0x10101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010198060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009900)
def st_1_6 : ℕ × ℕ × ℕ × ℕ := (0, 2, 32, 0x101029d00000200)
def st_1_7 : ℕ × ℕ × ℕ × ℕ := (0, 2, 32, 0x101029e00000200)
def st_2_1 : ℕ × ℕ × ℕ × ℕ := (0, 9, 368, 0x160000000000000000000000000000000000000000000000010101010101010101010101010101010101010101011601000000000000000000000000000000000000000000000202020202020202020202020202020202020202020216020000000000000000000000000000000000000000020202020202020202020202020202020202020202020202180300000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a0300000000000000000000000000000000010101010101010101010101010101010101010101010101010101011c04000000000000000000000000020202020202020202020202020202020202020202020202020202020202020220040000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250300000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
def st_2_2 : ℕ × ℕ × ℕ × ℕ := (0, 17, 368, 0x13000000000000000000000000000000000000000000000000000101010101010101010101010101010101010101140100000000000000000000000000000000000000000000000202020202020202020202020202020202020202021502000000000000000000000000000000000000000000000202020202020202020202020202020202020202020216030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160400000000000000000000000000000000000000000000010101010101010101010101010101010101010101041604000000000000000000000000000000000000000000000202020202020202020202020202020202020202020216050000000000000000000000000000000000000000000000020202020202020202020202020202020202020203150600000000000000000000000000000000000000000000000000000000000000000000000000000000000003041606000000000000000000000000000000000000000000000101010101010101010101010101010101010101010416070000000000000000000000000000000000000000000202020202020202020202020202020202020202020204170700000000000000000000000000000000000002020202020202020202020202020202020202020202020202051a0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a0700000000000000000000000000000000010101010101010101010101010101010101010101010101010101011c07000000000000000000000000020202020202020202020202020202020202020202020202020202020202020220060000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250400000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
def st_2_3 : ℕ × ℕ × ℕ × ℕ := (0, 33, 368, 0xb0000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010c0100000000000000000000000000000000000000000000000000000000000000020202020202020202020202020d0200000000000000000000000000000000000000000000000000000000000000020202020202020202020202020d0300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0400000000000000000000000000000000000000000000000000000000000000000101010101010101010101010c0500000000000000000000000000000000000000000000000000000000000000020202020202020202020202050d0500000000000000000000000000000000000000000000000000000000000002020202020202020202020202030e0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000040f070000000000000000000000000000000000000000000000000000000001010101010101010101010101010104100800000000000000000000000000000000000000000000000000000202020202020202020202020202020202061208000000000000000000000000000000000000000000000000000202020202020202020202020202020202030613090000000000000000000000000000000000000000000000000000000000000000000000000000000000000304140a0000000000000000000000000000000000000000000001010101010101010101010101010101010101010406160a0000000000000000000000000000000000000000000002020202020202020202020202020202020202020204160b0000000000000000000000000000000000000000000000020202020202020202020202020202020202020202150b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000609160a0000000000000000000000000000000000000000000001010101010101010101010101010101010101010407160b0000000000000000000000000000000000000000000000020202020202020202020202020202020202020205150c0000000000000000000000000000000000000000000000000202020202020202020202020202020202030303140c0000000000000000000000000000000000000000000000000000000000000000000000000000000000030304140d0000000000000000000000000000000000000000000000000101010101010101010101010101010101010405140d0000000000000000000000000000000000000000000002020202020202020202020202020202020202020506160c0000000000000000000000000000000000000000000002020202020202020202020202020202020202020306160d0000000000000000000000000000000000000000000000000000000000000000000000000000000000030306150d0000000000000000000000000000000000000000000001010101010101010101010101010101010101040406160c00000000000000000000000000000000000002020202020202020202020202020202020202020202040404071a0a0000000000000000000000000000000000000000020202020202020202020202020202020202020202020205180b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a0b00000000000000000000000000000000010101010101010101010101010101010101010101010101010101011c0a000000000000000000000000020202020202020202020202020202020202020202020202020202020202020220080000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250500000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
def st_2_4 : ℕ × ℕ × ℕ × ℕ := (0, 63, 368, 0x201020000000000000000000000000000000000000000000000000000000000000000000000000000000000000202020300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000304000000000000000000000000000000000000000000000000000000000000000000000000000000000101010104050000000000000000000000000000000000000000000000000000000000000000000000000000000202020202050600000000000000000000000000000000000000000000000000000000000000000000000000020202020202060706000000000000000000000000000000000000000000000000000000000000000000000000000000000000000408070000000000000000000000000000000000000000000000000000000000000000000000010101010101010105090800000000000000000000000000000000000000000000000000000000000000000000020202020202020202050a0900000000000000000000000000000000000000000000000000000000000000000002020202020202020202030b0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000004080d0a00000000000000000000000000000000000000000000000000000000000000010101010101010101010104080d0b00000000000000000000000000000000000000000000000000000000000000020202020202020202020202060d0c00000000000000000000000000000000000000000000000000000000000000000002020202020202020203060b0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000304080b0d00000000000000000000000000000000000000000000000000000000000000000001010101010101010104060b0e00000000000000000000000000000000000000000000000000000000000000000000020202020202020202040a0f00000000000000000000000000000000000000000000000000000000000000000002020202020202020202020b0f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1000000000000000000000000000000000000000000000000000000000000000000001010101010101010101070b100000000000000000000000000000000000000000000000000000000000000002020202020202020202050b0e0d0f000000000000000000000000000000000000000000000000000000000000000202020202020202020203090c0d10000000000000000000000000000000000000000000000000000000000000000000000000000000000004070a0d1100000000000000000000000000000000000000000000000000000000000000000001010101010101010405080b1200000000000000000000000000000000000000000000000000000000000000000002020202020202020505060b1200000000000000000000000000000000000000000000000000000000000000000002020202020202030303070b1300000000000000000000000000000000000000000000000000000000000000000000000000000000030304070a1400000000000000000000000000000000000000000000000000000000000000000001010101010101010405090b1400000000000000000000000000000000000000000000000000000000000000000002020202020202020202060b1500000000000000000000000000000000000000000000000000000000000000000002020202020202020206090b15000000000000000000000000000000000000000000000000000000000000000000000000000000000407080c0d14000000000000000000000000000000000000000000000000000000000000000101010101010101010405080c0d1500000000000000000000000000000000000000000000000000000000000002020202020202020202020505090e16000000000000000000000000000000000000000000000000000000000202020202020202020202030303070c1016000000000000000000000000000000000000000000000000000000000000000000000000000000030304070a1117000000000000000000000000000000000000000000000000000101010101010101010101010101010404070813170000000000000000000000000000000000000000000002020202020202020202020202020202020205060a0c1616000000000000000000000000000000000000000000000202020202020202020202020202020202020305080a161700000000000000000000000000000000000000000000000000000000000000000000000000000003030606081417000000000000000000000000000000000000000000000000010101010101010101010101010101040406060614160000000000000000000000000000000000000000000002020202020202020202020202020202040404070d1016140000000000000000000000000000000000000000000002020202020202020202020202020202020202050b0e161500000000000000000000000000000000000000000000000000000000000000000000000000000000000006091516000000000000000000000000000000000000000000000000000001010101010101010101010101010104070a1216000000000000000000000000000000000000000000000000000000020202020202020202020202020202050811170000000000000000000000000000000000000000000000000000020202020202020202020202020203030306121700000000000000000000000000000000000000000000000000000000000000000000000000000303030404041216000000000000000000000000000000000000000000000000000000010101010101010101010101010104040511170000000000000000000000000000000000000000000000000000020202020202020202020202020202020506121700000000000000000000000000000000000000000000000000020202020202020202020202020203030306071316000000000000000000000000000000000000000000000000000000000000000000000000030303040404070816140000000000000000000000000000000000000000000001010101010101010101010101010101010404040508161500000000000000000000000000000000000000000000000002020202020202020202020202020202020405081415000000000000000000000000000000000000000000000000020202020202020202020202020202020205050814140000000000000000000000000000000000000000000000000000000000000000000000000000030303060608161200000000000000000000000000000000000001010101010101010101010101010101010101040404060606091a0f000000000000000000000000000000000000000002020202020202020202020202020202020202020404040718100000000000000000000000000000000000000000020202020202020202020202020202020202020202020205181000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031a0f00000000000000000000000000000000010101010101010101010101010101010101010101010101010101011c0d0000000000000000000000000202020202020202020202020202020202020202020202020202020202020202200a0000000000000002020202020202020202020202020202020202020202020202020202020202020202020202250600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00)
def st_2_5 : ℕ × ℕ × ℕ × ℕ := (0, 91, 80, 0xe011c000000000000060b021d000000000000040b031e000000010105090e051e000002020205090c061f0202020203070a0b081f00000000000407080821000000000101010104270000000000000002012c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101402280000000000001014022900000000000c0d11032a00000006090a0e14052a0000000407080c11062b01010405070a0a0e082b0202020205050808082d0202020203030306082f00000000000303030831010101010001010108330202020000020202083502000000000002020837000000000000000002390000000000000001013b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a021c000005050508080a0619000303030306060607190001010101010404071b0000020202020202061d0000020202020202061f0000000000000000052100000000010101010423000000000202020204250000000000020202032700000000000000000329)
def st_2_6 : ℕ × ℕ × ℕ × ℕ := (41, 130, 32, 0x1b01481a1b02491417024b0d11024d0a0b024f070902510405025302020255000201570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001501480f1202490a0d024b0808024d0306024f03030251010102530202025500020157)
def st_3_1 : ℕ × ℕ × ℕ × ℕ := (0, 17, 400, 0x16000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101011701000000000000000000000000000000000000000000000000020202020202020202020202020202020202020202020202180200000000000000000000000000000000000000000000000000030303030303030303030303030303030303030303030317030000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303031704000000000000000000000000000000000000000000000000040404040404040404040404040404040404040404040404180400000000000000000000000000000000000000000000000000040404040404040404040404040404040404040404040517050000000000000000000000000000000000000000000000000003030303030303030303030303030303030303030303051706000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000406180600000000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010518070000000000000000000000000000000000000000000202020202020202020202020202020202020202020202020202061b070000000000000000000000000000000000000303030303030303030303030303030303030303030303030303030306061e06000000000000000000000000000000000303030303030303030303030303030303030303030303030303030303030303200700000000000000000000000004040404040404040404040404040404040404040404040404040404040404040404040424070000000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a060000000000000303030303030303030303030303030303030303030303030303030303030303030303030303030303032a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000)
def st_3_2 : ℕ × ℕ × ℕ × ℕ := (0, 33, 400, 0xc000000000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101010d010000000000000000000000000000000000000000000000000000000000000000000002020202020202020202020202020e020000000000000000000000000000000000000000000000000000000000000000000303030303030303030303030303030f0300000000000000000000000000000000000000000000000000000000000000000303030303030303030303030303030310040000000000000000000000000000000000000000000000000000000000000004040404040404040404040404040404041105000000000000000000000000000000000000000000000000000000000004040404040404040404040404040404040405130500000000000000000000000000000000000000000000000000000000030303030303030303030303030303030303030614060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061507000000000000000000000000000000000000000000000000000001010101010101010101010101010101010101010105160800000000000000000000000000000000000000000000000002020202020202020202020202020202020202020202020818080000000000000000000000000000000000000000000000000000030303030303030303030303030303030303030303071609000000000000000000000000000000000000000000000000000000030303030303030303030303030303030303030404150a000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040509160a000000000000000000000000000000000000000000000000000000040404040404040404040404040404040404050506150b000000000000000000000000000000000000000000000000000003030303030303030303030303030303030305060609160b000000000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a180a000000000000000000000000000000000000000000000000000001010101010101010101010101010101010507070707160b000000000000000000000000000000000000000000000000000000020202020202020202020202020202020206070708150c000000000000000000000000000000000000000000000000000003030303030303030303030303030303030306060809160c000000000000000000000000000000000000000000000000000000030303030303030303030303030303030303030709150d000000000000000000000000000000000000000000000000000004040404040404040404040404040404040404040709160d00000000000000000000000000000000000000000000000004040404040404040404040404040404040404040404080a180c000000000000000000000000000000000000000000000000000303030303030303030303030303030303030303030509170d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040408180d0000000000000000000000000000000000000000000001010101010101010101010101010101010101010101010505091a0c0000000000000000000000000000000000000202020202020202020202020202020202020202020202020202060609091e0a0000000000000000000000000000000000000303030303030303030303030303030303030303030303030303030306061e0b000000000000000000000000000000000303030303030303030303030303030303030303030303030303030303030303200b000000000000000000000000040404040404040404040404040404040404040404040404040404040404040404040404240a0000000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a080000000000000303030303030303030303030303030303030303030303030303030303030303030303030303030303032a050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000)
def st_3_3 : ℕ × ℕ × ℕ × ℕ := (0, 65, 384, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010501000000000000000000000000000000000000000000000000000000000000000000000000000000000202020202020602000000000000000000000000000000000000000000000000000000000000000000000000000000030303030303030703000000000000000000000000000000000000000000000000000000000000000000000000000003030303030303030804000000000000000000000000000000000000000000000000000000000000000000000000000404040404040404040905000000000000000000000000000000000000000000000000000000000000000000000000040404040404040404040a06000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303060c06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070d07000000000000000000000000000000000000000000000000000000000000000000010101010101010101010101070d08000000000000000000000000000000000000000000000000000000000000000000000202020202020202020202060c09000000000000000000000000000000000000000000000000000000000000000000000303030303030303030303030c0a0000000000000000000000000000000000000000000000000000000000000000000303030303030303030303040a0d0a000000000000000000000000000000000000000000000000000000000000000000040404040404040404040405090d0b000000000000000000000000000000000000000000000000000000000000000000000004040404040404040405060b0c000000000000000000000000000000000000000000000000000000000000000000000000030303030303030306070a0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000006070c0b0d000000000000000000000000000000000000000000000000000000000000000000000000010101010101010508090a0e000000000000000000000000000000000000000000000000000000000000000000000000020202020202020208090a0f0000000000000000000000000000000000000000000000000000000000000000000000030303030303030307090c0b0f000000000000000000000000000000000000000000000000000000000000000000000000030303030303040409090a1000000000000000000000000000000000000000000000000000000000000000000000000404040404040405090a0e0b100000000000000000000000000000000000000000000000000000000000000000000404040404040505060a0b0e0f0d0f000000000000000000000000000000000000000000000000000000000000000000030303030303050606090b0b0c0d10000000000000000000000000000000000000000000000000000000000000000000000000000000040606060a0a0d0c110000000000000000000000000000000000000000000000000000000000000000000001010101010105070707070d0c1200000000000000000000000000000000000000000000000000000000000000000202020202020202060707080c0f0e120000000000000000000000000000000000000000000000000000000000000003030303030303030303060608090f0f130000000000000000000000000000000000000000000000000000000000000303030303030303030303030307090d10140000000000000000000000000000000000000000000000000000000004040404040404040404040404040407090f12140000000000000000000000000000000000000000000000000000000404040404040404040404040404040404040a13150000000000000000000000000000000000000000000000000003030303030303030303030303030303030303090d1515000000000000000000000000000000000000000000000000000000000000000000000000000000000000060a0c12181400000000000000000000000000000000000000000000000000010101010101010101010101010101010105070b1115150000000000000000000000000000000000000000000000000000000202020202020202020202020202020206060c13160000000000000000000000000000000000000000000000000000000303030303030303030303030303030303090f13160000000000000000000000000000000000000000000000000000000303030303030303030303030303040404080c131700000000000000000000000000000000000000000000000000000000040404040404040404040404040405050909121700000000000000000000000000000000000000000000000000000004040404040404040404040505050506060e12131600000000000000000000000000000000000000000000000000000003030303030303030303030505060606070b0f131700000000000000000000000000000000000000000000000000000000000000000000000000040406060707080b0c131700000000000000000000000000000000000000000000000000010101010101010101010101050507070808090f12151600000000000000000000000000000000000000000000020202020202020202020202020206060808090c0f0f131318140000000000000000000000000000000000000000000000000003030303030303030303030303060609090c0c1010151500000000000000000000000000000000000000000000000000000003030303030303030303030303070909090d0d13160000000000000000000000000000000000000000000000000000000404040404040404040404040404080a0a0a0a1316000000000000000000000000000000000000000000000000000000040404040404040404040404050505090a0a0b131700000000000000000000000000000000000000000000000000000000030303030303030303030505060609090b0c12170000000000000000000000000000000000000000000000000000000000000000000000000404060606060a0a0c0d131600000000000000000000000000000000000000000000000000000001010101010101010101010505070707070b0d131700000000000000000000000000000000000000000000000000000002020202020202020202020206060707070b0d131700000000000000000000000000000000000000000000000000030303030303030303030303030306060608080b0d151600000000000000000000000000000000000000000000030303030303030303030303030303030307070808080c0e18140000000000000000000000000000000000000000000000000404040404040404040404040404040404070707090d16150000000000000000000000000000000000000000000000000404040404040404040404040404040404040406080c16150000000000000000000000000000000000000000000003030303030303030303030303030303030303030307070b18140000000000000000000000000000000000000000000000000000000000000000000000000000000004040408080c1a1200000000000000000000000000000000010101010101010101010101010101010101010101010105050509090c0c1e0f000000000000000000000000000000000202020202020202020202020202020202020202020202020202060609091e10000000000000000000000000000000000303030303030303030303030303030303030303030303030303030306061e1000000000000000000000000000000303030303030303030303030303030303030303030303030303030303030303200f00000000000000000000040404040404040404040404040404040404040404040404040404040404040404040404240d000000000404040404040404040404040404040404040404040404040404040404040404040404040404040404042a0a000000000303030303030303030303030303030303030303030303030303030303030303030303030303030303032a06000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e02)
def st_3_4 : ℕ × ℕ × ℕ × ℕ := (2, 102, 88, 0xf0116000000000000090f120316000000090a0e0f12150615000005060a0b0e0f12071600050606090b0b0c13081700040606060a0a0d130918000001010105070707071c000000020202020206061f00000000000000030302250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019012900000000001215191c0428000000000e0e14161c05290000000d0d0d13161a062a000a0a0a0a1014161c082a05090a0a0b0e101117092b05060609090b0b0e10092d0404060606060a0a0b092f01010105050707070709310202020202020606070933030303030000030303093503030300000000030309370000000000000004040239000000000000000004013b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0f11032100000b0b0c0c0c1012071e000608080b0b0b0d11081f00000307070708080a07210000000404040407070623000000040404040404062500000000030303030305270000000000000000000529000000000001010101042b000000000002020202042d000000000000030303032f000000000000000303023100000000000000000401330000000000000000040135)
def st_3_5 : ℕ × ℕ × ℕ × ℕ := (57, 152, 32, 0x252c02411a2102431819024515150247141602491011024b0d10024d0a0c024f0007015100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023014e1c1f024f16190251121302530f1102550d0d0257090a02590808025b0505025d)
def st_4_1 : ℕ × ℕ × ℕ × ℕ := (0, 33, 376, 0xb000000000000000000000000000000000000000000000000000000000000000000000101010101010101010101010c010000000000000000000000000000000000000000000000000000000000000000020202020202020202020202020d020000000000000000000000000000000000000000000000000000000000000000030303030303030303030303030d030000000000000000000000000000000000000000000000000000000000000000000404040404040404040404040c040000000000000000000000000000000000000000000000000000000000000000000404040404040404040404040c050000000000000000000000000000000000000000000000000000000000000000050505050505050505050505050d050000000000000000000000000000000000000000000000000000000000000006060606060606060606060606060e060000000000000000000000000000000000000000000000000000000000000606060606060606060606060606070f07000000000000000000000000000000000000000000000000000000000007070707070707070707070707070707100800000000000000000000000000000000000000000000000000000007070707070707070707070707070707080812080000000000000000000000000000000000000000000000000000060606060606060606060606060606060608091309000000000000000000000000000000000000000000000000000707070707070707070707070707070707070709140a00000000000000000000000000000000000000000000000707070707070707070707070707070707070708080a160a000000000000000000000000000000000000000000000000000606060606060606060606060606060606080909140b000000000000000000000000000000000000000000000000000404040404040404040404040404040407090a0a140b00000000000000000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a160a0000000000000000000000000000000000000000000000000101010101010101010101010101010106090b0b0b150b0000000000000000000000000000000000000000000000000000020202020202020202020202020202070a0b0b130c0000000000000000000000000000000000000000000000000003030303030303030303030303030303080a0a0c140c00000000000000000000000000000000000000000000000000000404040404040404040404040404040408080b130d00000000000000000000000000000000000000000000000000040404040404040404040404040404040404090c140d0000000000000000000000000000000000000000000000050505050505050505050505050505050505050a0c0c160c000000000000000000000000000000000000000000000000000606060606060606060606060606060606060a0a140d00000000000000000000000000000000000000000000000000060606060606060606060606060606060606060b140d000000000000000000000000000000000000000000000007070707070707070707070707070707070707070b0b160c0000000000000000000000000000000000000000000707070707070707070707070707070707070707070a0a0a180a000000000000000000000000000000000000000000060606060606060606060606060606060606060606060606180b000000000000000000000000000000000000000007070707070707070707070707070707070707070707070707190b0000000000000000000000000000000000070707070707070707070707070707070707070707070707070707071c0a000000000000000000000000000606060606060606060606060606060606060606060606060606060606060606200800000000000000000404040404040404040404040404040404040404040404040404040404040404040404040425050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00)
def st_4_2 : ℕ × ℕ × ℕ × ℕ := (0, 63, 376, 0x2010200000000000000000000000000000000000000000000000000000000000000000000000000000000000000030302030000000000000000000000000000000000000000000000000000000000000000000000000000000000000404040304000000000000000000000000000000000000000000000000000000000000000000000000000000000004040404040500000000000000000000000000000000000000000000000000000000000000000000000000000000050505050505060000000000000000000000000000000000000000000000000000000000000000000000000000060606060606060706000000000000000000000000000000000000000000000000000000000000000000000000000606060606060607080700000000000000000000000000000000000000000000000000000000000000000000000007070707070707070809080000000000000000000000000000000000000000000000000000000000000000000000070707070707070707080a090000000000000000000000000000000000000000000000000000000000000000000006060606060606060606090b0a00000000000000000000000000000000000000000000000000000000000000000707070707070707070707090a0d0a00000000000000000000000000000000000000000000000000000000000000000707070707070707070707080b0d0b00000000000000000000000000000000000000000000000000000000000000000000060606060606060606090b0b0c00000000000000000000000000000000000000000000000000000000000000000000000404040404040404090a0a0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000080b0d0b0d000000000000000000000000000000000000000000000000000000000000000000000001010101010101060b0c0a0e000000000000000000000000000000000000000000000000000000000000000000000002020202020202020a0d0a0f000000000000000000000000000000000000000000000000000000000000000000000303030303030303080d0e0b0f000000000000000000000000000000000000000000000000000000000000000000000004040404040404040c0e0a100000000000000000000000000000000000000000000000000000000000000000000004040404040405050a0e0e0b1000000000000000000000000000000000000000000000000000000000000000000505050505050506060e0f0f0f0d0f00000000000000000000000000000000000000000000000000000000000000000606060606060606070c0f10100d100000000000000000000000000000000000000000000000000000000000000000000006060606070707080e10100b110000000000000000000000000000000000000000000000000000000000000000000000070707070808080c0f0f0a120000000000000000000000000000000000000000000000000000000000000000000007070708080808080d0d120b120000000000000000000000000000000000000000000000000000000000000000000000060608090909090909110a130000000000000000000000000000000000000000000000000000000000000000000000070707090a0a0a0a0a0f0a1400000000000000000000000000000000000000000000000000000000000000000000070708080a0a0a0a0b0b130b140000000000000000000000000000000000000000000000000000000000000000000000060809090b0b0b0b0c110a15000000000000000000000000000000000000000000000000000000000000000000000407090a0a0b0b0c0c0d130b1500000000000000000000000000000000000000000000000000000000000000000005080a0a0a0a0c0c0d1114140d140000000000000000000000000000000000000000000000000000000000000000010106090b0b0b0b0d0d0d12120d150000000000000000000000000000000000000000000000000000000000000002020202070a0b0b0c0c0d0d0e0e0e160000000000000000000000000000000000000000000000000000000000030303030303080a0a0c0c0c0c0e0f14101600000000000000000000000000000000000000000000000000000000040404040404040408080b0d0d0d0d0f10111700000000000000000000000000000000000000000000000000000404040404040404040404090c0d0d0d0e101413170000000000000000000000000000000000000000000000050505050505050505050505050a0c0c0c0e0e1013151616000000000000000000000000000000000000000000000000000006060606060606060606060a0a0d0d0d0f0f11131700000000000000000000000000000000000000000000000000000006060606060606060606060b0d0d0e0e10131217000000000000000000000000000000000000000000000000000007070707070707070707070b0b0c0e0f0f141413160000000000000000000000000000000000000000000000070707070707070707070707070a0a0a0f101014141416140000000000000000000000000000000000000000000000000600060606060606060606060606060b0e101010101515000000000000000000000000000000000000000000000000000000000707070707070707070707070c0f1111111116000000000000000000000000000000000000000000000000000000000707070707070707070708080d10111112111600000000000000000000000000000000000000000000000000000000060606060606060606060808090e101012111700000000000000000000000000000000000000000000000000000000000404040404040404070709090e0e111210170000000000000000000000000000000000000000000000000000000000000000000000050508080a0a0f111113111600000000000000000000000000000000000000000000000000000000010101010101010101060609090b0f0f121117000000000000000000000000000000000000000000000000000000000202020202020202020207070a0a0b0e111117000000000000000000000000000000000000000000000000000003030303030303030303030308080a0a0a0f121316000000000000000000000000000000000000000000000004040404040404040404040404040808080b0b10121216140000000000000000000000000000000000000000000000000000040404040404040404040404040409090c1010131500000000000000000000000000000000000000000000000000000005050505050505050505050505050a0a0c0e121500000000000000000000000000000000000000000000000000000606060606060606060606060606060a0a0a0f131400000000000000000000000000000000000000000000000606060606060606060606060606060606060b0b0f0f16120000000000000000000000000000000000000000000707070707070707070707070707070707070b0b0b0e0e0e180f0000000000000000000000000000000000000000000007070707070707070707070707070707070707070a0a0a17100000000000000000000000000000000000000000000606060606060606060606060606060606060606060606061810000000000000000000000000000000000000000007070707070707070707070707070707070707070707070707190f0000000000000000000000000000000000070707070707070707070707070707070707070707070707070707071c0d000000000000000000000000000606060606060606060606060606060606060606060606060606060606060606200a00000000000000000404040404040404040404040404040404040404040404040404040404040404040404040425060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00)
def st_4_3 : ℕ × ℕ × ℕ × ℕ := (0, 91, 72, 0x131b021c00000000121319031d00000010111315041e000f0f1214151b061e080d0d12131519071f090909091113140721000a0a0a0a0a0f06240000000000080a022a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002326260328000000001f24240329000000191d1e20042a001317191a1e20062a12121317171a1c072b11111113131317072d0d101111121213072f09090e10101212073109090a000e0e110733080800000a0a0a07350800000000090b07370000000000000a0139000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0e13031c0a0a0a0f0f13130719060606060b0b0b071b00070707070707061d00000707070707051f00000606060606052100000007070707042300000007070707042500000000060606032700000000040404032900000000000000022b)
def st_4_4 : ℕ × ℕ × ℕ × ℕ := (43, 131, 32, 0x3c01493438024a2c32024c2628024e23230250202002521a1c0254001a0156000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a01492125024a1d1d024c1919024e17170250141802521010025400100156)
def st_5_1 : ℕ × ℕ × ℕ × ℕ := (0, 65, 360, 0x400000000000000000000000000000000000000000000000000000000000000000000000000000001010101010501000000000000000000000000000000000000000000000000000000000000000000000000000202020202020602000000000000000000000000000000000000000000000000000000000000000000000000030303030303030703000000000000000000000000000000000000000000000000000000000000000000000004040404040404040804000000000000000000000000000000000000000000000000000000000000000000000505050505050505050905000000000000000000000000000000000000000000000000000000000000000000050505050505050505050a06000000000000000000000000000000000000000000000000000000000000000606060606060606060606060c06000000000000000000000000000000000000000000000000000000000000070707070707070707070707070d07000000000000000000000000000000000000000000000000000000000008080808080808080808080808080e08000000000000000000000000000000000000000000000000000000000808080808080808080808080808090f09000000000000000000000000000000000000000000000000000000000009090909090909090909090909090e0a000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0a00000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0b0b0e0b00000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0c0e0c00000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0c0c0e0d00000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0c0d0d0e0d00000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0d0e0e0e00000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0e0e0f000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0d0d0d0f0f0f0000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0e0e0e0d100000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0e0e0f0f0f0d10000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0e0f0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0d0f10101010100e1000000000000000000000000000000000000000000000000000000000000d0d0d0d0d0d0d0e0e10111111110e1100000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0e0f0f111111110e1200000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0d0f1010121212120e1200000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0b0e1011111212130e1300000000000000000000000000000000000000000000000000000000000b0b0b0b0b0b0c0c0f11111111130e14000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0c0d0d1012121212140f14000000000000000000000000000000000000000000000000000000000008080808080b0d0e0e11121213130e15000000000000000000000000000000000000000000000000000000000505050505090c0e0f0f11111314140f1500000000000000000000000000000000000000000000000000000000000000060a0d0f0f0f0f121414141411140000000000000000000000000000000000000000000000000000010101010101070b0e10101010131515151115000000000000000000000000000000000000000000000000000002020202020202080c0f101011111415151116000000000000000000000000000000000000000000000000030303030303030303090d0f0f1112121414161316000000000000000000000000000000000000000000000004040404040404040404040a0d0d1012121212151417000000000000000000000000000000000000000000050505050505050505050505050a0a0e1113131313161617000000000000000000000000000000000000050505050505050505050505050505050b0f12131314141616191600000000000000000000000000000000000006060606060606060606060606060606060c10121214141414191700000000000000000000000000000000000000000707070707070707070707070707070d101013151515151717000000000000000000000000000000000000000008080808080808080808080808080d0d1114151515151517160000000000000000000000000000000000000808080808080808080808080808080e1214141414141414141914000000000000000000000000000000000000090909090909090909090909090909090f121215151515151519150000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f1315151515151616000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a10131314141416151600000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b1010121212151417000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0f0f0f13161517000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a10141616151600000000000000000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1114141417000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c11111515170000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12151516160000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d121214141419140000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111191500000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c12171500000000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d121217140000000000000000000000000000000000000d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d111111191200000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f1d0f000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1b10000000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1b1000000000000000000000000000000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b1d0f0000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a1f0d00000000000000000808080808080808080808080808080808080808080808080808080808080808080808230a000000050505050505050505050505050505050505050505050505050505050505050505050505050505052806000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b02)
def st_5_2 : ℕ × ℕ × ℕ × ℕ := (2, 99, 88, 0x160116000000000000001717021700000000000017171703180000000000161718180419000000121616181819061900001013161717171a071a00040e13141718181a081b05050b121416181819091c050606061014141717091e00000006060607070d06230000000000070707070427000000000000080808032a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002729022a000000000000002426022b00000000001f1f2127042b00001e1e1e20242828072a1a1d1e1e1f1f252528092a00151a1b1b1d1d1f20082d000c1216191b1b1b1b082f000d0d0d13171a1c1c0831000d0000000e14181b083300000000000e0e0f1404350000000000000d0d0f03370000000000000b0b0b0339000000000000000b0c023b000000000000000a0a023d000000000000000008013f000000000000000005014100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c011e000000000000000019011f000000000000141416031f000000001111111117051e0000000c0c0c0c1212061e000000000d0d0d0d0d0520000000000d0d0d0d0d052200000000000c0c0c0c04240000000000000a0a0a03260000000000000b0b0b0328000000000000000b0b022a000000000000000a0a022c000000000000000008012e)
def st_5_3 : ℕ × ℕ × ℕ × ℕ := (50, 140, 32, 0x400147393d02483637024a2f35024c2b2c024e252602502223025221210254181f0256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000414402483c3e024a3339024c3030024e2a2b0250272702521e220254191f025600190158)
def st_6_1 : ℕ × ℕ × ℕ × ℕ := (1, 94, 72, 0x1a011a00000000001a1b021b000000001b1b1b031c00001a1b1b1c1c051c001a1a1a1a1c1d061d1b1b1b1b1b1b1d071e191b1c1c1c1c1c07200000191a1a1c1c052400000015181a1b042700000000161616032a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002929022a00002828282828052800292929292929062923272929292929072a24242427272828072c23242424242426072e1d212323232323073012191e212124240732130000001e1e22073400000000141a1a033600000000001414023800000000001515023a00000000000015013c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1b021e000015151a1a1a051c14141414141418071c00121212121212061e000f0f0f0f0f0f0620000010101010100522000000101010100424000000000f0f0f032600000000000d0d022800000000000a0a022a00000000000006012c)
def st_6_2 : ℕ × ℕ × ℕ × ℕ := (46, 134, 32, 0x4601494345024a4044024c3e40024e3c3e02502f3902522e2f0254002f0156000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004401493d3e024a373b024c3838024e3638025033330252262d025400240156)
def st_7_1 : ℕ × ℕ × ℕ × ℕ := (52, 142, 32, 0x44460246444502484343024a4141024c4242024e42430250414102523f41025400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004848024a4646024c4747024e4447025040400252404002543f3f02563b3d0258)

def stTable : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 1, 1 => st_1_1
  | 1, 2 => st_1_2
  | 1, 3 => st_1_3
  | 1, 4 => st_1_4
  | 1, 5 => st_1_5
  | 1, 6 => st_1_6
  | 1, 7 => st_1_7
  | 2, 1 => st_2_1
  | 2, 2 => st_2_2
  | 2, 3 => st_2_3
  | 2, 4 => st_2_4
  | 2, 5 => st_2_5
  | 2, 6 => st_2_6
  | 3, 1 => st_3_1
  | 3, 2 => st_3_2
  | 3, 3 => st_3_3
  | 3, 4 => st_3_4
  | 3, 5 => st_3_5
  | 4, 1 => st_4_1
  | 4, 2 => st_4_2
  | 4, 3 => st_4_3
  | 4, 4 => st_4_4
  | 5, 1 => st_5_1
  | 5, 2 => st_5_2
  | 5, 3 => st_5_3
  | 6, 1 => st_6_1
  | 6, 2 => st_6_2
  | 7, 1 => st_7_1
  | _, _ => (0, 0, 0, 0)

set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_1_c0 : Holds (everyFrom (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 0 2 = true) := ⟨by decide +kernel⟩
theorem vst_1_1 : verifyStage (stTable 1 1) (fun m b => bell 1 m b (certified stTable 1 0)) = true := by
  refine verifyStage_of_rows st_1_1 (fun m b => bell 1 m b (certified stTable 1 0)) 2 rfl ?_
  have h0 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 0 = true := every_lt_start st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))
  have h1 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 2 = true := every_append 2 h0 vst_1_1_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_2_c0 : Holds (everyFrom (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 0 2 = true) := ⟨by decide +kernel⟩
theorem vst_1_2 : verifyStage (stTable 1 2) (fun m b => bell 2 m b (certified stTable 1 1)) = true := by
  refine verifyStage_of_rows st_1_2 (fun m b => bell 2 m b (certified stTable 1 1)) 2 rfl ?_
  have h0 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 0 = true := every_lt_start st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))
  have h1 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 2 = true := every_append 2 h0 vst_1_2_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_3_c0 : Holds (everyFrom (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 0 2 = true) := ⟨by decide +kernel⟩
theorem vst_1_3 : verifyStage (stTable 1 3) (fun m b => bell 3 m b (certified stTable 1 2)) = true := by
  refine verifyStage_of_rows st_1_3 (fun m b => bell 3 m b (certified stTable 1 2)) 2 rfl ?_
  have h0 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 0 = true := every_lt_start st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))
  have h1 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 2 = true := every_append 2 h0 vst_1_3_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_4_c0 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 0 2 = true) := ⟨by decide +kernel⟩
theorem vst_1_4 : verifyStage (stTable 1 4) (fun m b => bell 4 m b (certified stTable 1 3)) = true := by
  refine verifyStage_of_rows st_1_4 (fun m b => bell 4 m b (certified stTable 1 3)) 2 rfl ?_
  have h0 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 0 = true := every_lt_start st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))
  have h1 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 2 = true := every_append 2 h0 vst_1_4_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_5_c0 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 0 2 = true) := ⟨by decide +kernel⟩
theorem vst_1_5 : verifyStage (stTable 1 5) (fun m b => bell 5 m b (certified stTable 1 4)) = true := by
  refine verifyStage_of_rows st_1_5 (fun m b => bell 5 m b (certified stTable 1 4)) 2 rfl ?_
  have h0 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 0 = true := every_lt_start st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))
  have h1 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 2 = true := every_append 2 h0 vst_1_5_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_6_c0 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 0 2 = true) := ⟨by decide +kernel⟩
theorem vst_1_6 : verifyStage (stTable 1 6) (fun m b => bell 6 m b (certified stTable 1 5)) = true := by
  refine verifyStage_of_rows st_1_6 (fun m b => bell 6 m b (certified stTable 1 5)) 2 rfl ?_
  have h0 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 0 = true := every_lt_start st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))
  have h1 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 2 = true := every_append 2 h0 vst_1_6_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_1_7_c0 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 0 2 = true) := ⟨by decide +kernel⟩
theorem vst_1_7 : verifyStage (stTable 1 7) (fun m b => bellExact 7 m b (certified stTable 1 6)) = true := by
  refine verifyStage_of_rows st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6)) 2 rfl ?_
  have h0 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 0 = true := every_lt_start st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))
  have h1 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 2 = true := every_append 2 h0 vst_1_7_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_1_c0 : Holds (everyFrom (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 0 9 = true) := ⟨by decide +kernel⟩
theorem vst_2_1 : verifyStage (stTable 2 1) (fun m b => bell 2 m b (certified stTable 2 0)) = true := by
  refine verifyStage_of_rows st_2_1 (fun m b => bell 2 m b (certified stTable 2 0)) 9 rfl ?_
  have h0 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 0 = true := every_lt_start st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))
  have h1 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 9 = true := every_append 9 h0 vst_2_1_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_2_c0 : Holds (everyFrom (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 0 17 = true) := ⟨by decide +kernel⟩
theorem vst_2_2 : verifyStage (stTable 2 2) (fun m b => bell 3 m b (certified stTable 2 1)) = true := by
  refine verifyStage_of_rows st_2_2 (fun m b => bell 3 m b (certified stTable 2 1)) 17 rfl ?_
  have h0 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 0 = true := every_lt_start st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))
  have h1 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 17 = true := every_append 17 h0 vst_2_2_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c0 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_3_c1 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 24 9 = true) := ⟨by decide +kernel⟩
theorem vst_2_3 : verifyStage (stTable 2 3) (fun m b => bell 4 m b (certified stTable 2 2)) = true := by
  refine verifyStage_of_rows st_2_3 (fun m b => bell 4 m b (certified stTable 2 2)) 33 rfl ?_
  have h0 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 0 = true := every_lt_start st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))
  have h1 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 24 = true := every_append 24 h0 vst_2_3_c0.out rfl
  have h2 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 33 = true := every_append 33 h1 vst_2_3_c1.out rfl
  exact h2
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c0 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c1 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 24 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_4_c2 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 48 15 = true) := ⟨by decide +kernel⟩
theorem vst_2_4 : verifyStage (stTable 2 4) (fun m b => bell 5 m b (certified stTable 2 3)) = true := by
  refine verifyStage_of_rows st_2_4 (fun m b => bell 5 m b (certified stTable 2 3)) 63 rfl ?_
  have h0 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 0 = true := every_lt_start st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))
  have h1 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 24 = true := every_append 24 h0 vst_2_4_c0.out rfl
  have h2 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 48 = true := every_append 48 h1 vst_2_4_c1.out rfl
  have h3 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 63 = true := every_append 63 h2 vst_2_4_c2.out rfl
  exact h3
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c0 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c1 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 24 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c2 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 48 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_5_c3 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 72 19 = true) := ⟨by decide +kernel⟩
theorem vst_2_5 : verifyStage (stTable 2 5) (fun m b => bell 6 m b (certified stTable 2 4)) = true := by
  refine verifyStage_of_rows st_2_5 (fun m b => bell 6 m b (certified stTable 2 4)) 91 rfl ?_
  have h0 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 0 = true := every_lt_start st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))
  have h1 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 24 = true := every_append 24 h0 vst_2_5_c0.out rfl
  have h2 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 48 = true := every_append 48 h1 vst_2_5_c1.out rfl
  have h3 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 72 = true := every_append 72 h2 vst_2_5_c2.out rfl
  have h4 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 91 = true := every_append 91 h3 vst_2_5_c3.out rfl
  exact h4
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c0 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 41 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c1 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 65 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c2 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 89 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_2_6_c3 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 113 17 = true) := ⟨by decide +kernel⟩
theorem vst_2_6 : verifyStage (stTable 2 6) (fun m b => bellExact 7 m b (certified stTable 2 5)) = true := by
  refine verifyStage_of_rows st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5)) 130 rfl ?_
  have h0 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 41 = true := every_lt_start st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))
  have h1 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 65 = true := every_append 65 h0 vst_2_6_c0.out rfl
  have h2 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 89 = true := every_append 89 h1 vst_2_6_c1.out rfl
  have h3 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 113 = true := every_append 113 h2 vst_2_6_c2.out rfl
  have h4 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 130 = true := every_append 130 h3 vst_2_6_c3.out rfl
  exact h4
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_1_c0 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 0 17 = true) := ⟨by decide +kernel⟩
theorem vst_3_1 : verifyStage (stTable 3 1) (fun m b => bell 3 m b (certified stTable 3 0)) = true := by
  refine verifyStage_of_rows st_3_1 (fun m b => bell 3 m b (certified stTable 3 0)) 17 rfl ?_
  have h0 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 0 = true := every_lt_start st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))
  have h1 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 17 = true := every_append 17 h0 vst_3_1_c0.out rfl
  exact h1
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c0 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_2_c1 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 24 9 = true) := ⟨by decide +kernel⟩
theorem vst_3_2 : verifyStage (stTable 3 2) (fun m b => bell 4 m b (certified stTable 3 1)) = true := by
  refine verifyStage_of_rows st_3_2 (fun m b => bell 4 m b (certified stTable 3 1)) 33 rfl ?_
  have h0 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 0 = true := every_lt_start st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))
  have h1 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 24 = true := every_append 24 h0 vst_3_2_c0.out rfl
  have h2 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 33 = true := every_append 33 h1 vst_3_2_c1.out rfl
  exact h2
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c0 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c1 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 24 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_3_c2 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 48 17 = true) := ⟨by decide +kernel⟩
theorem vst_3_3 : verifyStage (stTable 3 3) (fun m b => bell 5 m b (certified stTable 3 2)) = true := by
  refine verifyStage_of_rows st_3_3 (fun m b => bell 5 m b (certified stTable 3 2)) 65 rfl ?_
  have h0 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 0 = true := every_lt_start st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))
  have h1 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 24 = true := every_append 24 h0 vst_3_3_c0.out rfl
  have h2 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 48 = true := every_append 48 h1 vst_3_3_c1.out rfl
  have h3 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 65 = true := every_append 65 h2 vst_3_3_c2.out rfl
  exact h3
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c0 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 2 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c1 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 26 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c2 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 50 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c3 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 74 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_4_c4 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 98 4 = true) := ⟨by decide +kernel⟩
theorem vst_3_4 : verifyStage (stTable 3 4) (fun m b => bell 6 m b (certified stTable 3 3)) = true := by
  refine verifyStage_of_rows st_3_4 (fun m b => bell 6 m b (certified stTable 3 3)) 102 rfl ?_
  have h0 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 2 = true := every_lt_start st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))
  have h1 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 26 = true := every_append 26 h0 vst_3_4_c0.out rfl
  have h2 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 50 = true := every_append 50 h1 vst_3_4_c1.out rfl
  have h3 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 74 = true := every_append 74 h2 vst_3_4_c2.out rfl
  have h4 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 98 = true := every_append 98 h3 vst_3_4_c3.out rfl
  have h5 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 102 = true := every_append 102 h4 vst_3_4_c4.out rfl
  exact h5
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c0 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 57 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c1 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 81 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c2 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 105 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_3_5_c3 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 129 23 = true) := ⟨by decide +kernel⟩
theorem vst_3_5 : verifyStage (stTable 3 5) (fun m b => bellExact 7 m b (certified stTable 3 4)) = true := by
  refine verifyStage_of_rows st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4)) 152 rfl ?_
  have h0 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 57 = true := every_lt_start st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))
  have h1 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 81 = true := every_append 81 h0 vst_3_5_c0.out rfl
  have h2 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 105 = true := every_append 105 h1 vst_3_5_c1.out rfl
  have h3 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 129 = true := every_append 129 h2 vst_3_5_c2.out rfl
  have h4 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 152 = true := every_append 152 h3 vst_3_5_c3.out rfl
  exact h4
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c0 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_1_c1 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 24 9 = true) := ⟨by decide +kernel⟩
theorem vst_4_1 : verifyStage (stTable 4 1) (fun m b => bell 4 m b (certified stTable 4 0)) = true := by
  refine verifyStage_of_rows st_4_1 (fun m b => bell 4 m b (certified stTable 4 0)) 33 rfl ?_
  have h0 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 0 = true := every_lt_start st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))
  have h1 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 24 = true := every_append 24 h0 vst_4_1_c0.out rfl
  have h2 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 33 = true := every_append 33 h1 vst_4_1_c1.out rfl
  exact h2
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c0 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c1 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 24 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_2_c2 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 48 15 = true) := ⟨by decide +kernel⟩
theorem vst_4_2 : verifyStage (stTable 4 2) (fun m b => bell 5 m b (certified stTable 4 1)) = true := by
  refine verifyStage_of_rows st_4_2 (fun m b => bell 5 m b (certified stTable 4 1)) 63 rfl ?_
  have h0 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 0 = true := every_lt_start st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))
  have h1 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 24 = true := every_append 24 h0 vst_4_2_c0.out rfl
  have h2 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 48 = true := every_append 48 h1 vst_4_2_c1.out rfl
  have h3 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 63 = true := every_append 63 h2 vst_4_2_c2.out rfl
  exact h3
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c0 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c1 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 24 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c2 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 48 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_3_c3 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 72 19 = true) := ⟨by decide +kernel⟩
theorem vst_4_3 : verifyStage (stTable 4 3) (fun m b => bell 6 m b (certified stTable 4 2)) = true := by
  refine verifyStage_of_rows st_4_3 (fun m b => bell 6 m b (certified stTable 4 2)) 91 rfl ?_
  have h0 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 0 = true := every_lt_start st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))
  have h1 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 24 = true := every_append 24 h0 vst_4_3_c0.out rfl
  have h2 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 48 = true := every_append 48 h1 vst_4_3_c1.out rfl
  have h3 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 72 = true := every_append 72 h2 vst_4_3_c2.out rfl
  have h4 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 91 = true := every_append 91 h3 vst_4_3_c3.out rfl
  exact h4
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c0 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 43 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c1 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 67 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c2 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 91 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_4_4_c3 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 115 16 = true) := ⟨by decide +kernel⟩
theorem vst_4_4 : verifyStage (stTable 4 4) (fun m b => bellExact 7 m b (certified stTable 4 3)) = true := by
  refine verifyStage_of_rows st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3)) 131 rfl ?_
  have h0 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 43 = true := every_lt_start st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))
  have h1 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 67 = true := every_append 67 h0 vst_4_4_c0.out rfl
  have h2 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 91 = true := every_append 91 h1 vst_4_4_c1.out rfl
  have h3 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 115 = true := every_append 115 h2 vst_4_4_c2.out rfl
  have h4 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 131 = true := every_append 131 h3 vst_4_4_c3.out rfl
  exact h4
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c0 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 0 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c1 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 24 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_1_c2 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 48 17 = true) := ⟨by decide +kernel⟩
theorem vst_5_1 : verifyStage (stTable 5 1) (fun m b => bell 5 m b (certified stTable 5 0)) = true := by
  refine verifyStage_of_rows st_5_1 (fun m b => bell 5 m b (certified stTable 5 0)) 65 rfl ?_
  have h0 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 0 = true := every_lt_start st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))
  have h1 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 24 = true := every_append 24 h0 vst_5_1_c0.out rfl
  have h2 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 48 = true := every_append 48 h1 vst_5_1_c1.out rfl
  have h3 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 65 = true := every_append 65 h2 vst_5_1_c2.out rfl
  exact h3
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c0 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 2 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c1 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 26 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c2 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 50 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c3 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 74 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_2_c4 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 98 1 = true) := ⟨by decide +kernel⟩
theorem vst_5_2 : verifyStage (stTable 5 2) (fun m b => bell 6 m b (certified stTable 5 1)) = true := by
  refine verifyStage_of_rows st_5_2 (fun m b => bell 6 m b (certified stTable 5 1)) 99 rfl ?_
  have h0 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 2 = true := every_lt_start st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))
  have h1 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 26 = true := every_append 26 h0 vst_5_2_c0.out rfl
  have h2 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 50 = true := every_append 50 h1 vst_5_2_c1.out rfl
  have h3 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 74 = true := every_append 74 h2 vst_5_2_c2.out rfl
  have h4 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 98 = true := every_append 98 h3 vst_5_2_c3.out rfl
  have h5 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 99 = true := every_append 99 h4 vst_5_2_c4.out rfl
  exact h5
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c0 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 50 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c1 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 74 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c2 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 98 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_5_3_c3 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 122 18 = true) := ⟨by decide +kernel⟩
theorem vst_5_3 : verifyStage (stTable 5 3) (fun m b => bellExact 7 m b (certified stTable 5 2)) = true := by
  refine verifyStage_of_rows st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2)) 140 rfl ?_
  have h0 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 50 = true := every_lt_start st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))
  have h1 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 74 = true := every_append 74 h0 vst_5_3_c0.out rfl
  have h2 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 98 = true := every_append 98 h1 vst_5_3_c1.out rfl
  have h3 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 122 = true := every_append 122 h2 vst_5_3_c2.out rfl
  have h4 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 140 = true := every_append 140 h3 vst_5_3_c3.out rfl
  exact h4
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c0 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 1 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c1 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 25 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c2 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 49 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_1_c3 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 73 21 = true) := ⟨by decide +kernel⟩
theorem vst_6_1 : verifyStage (stTable 6 1) (fun m b => bell 6 m b (certified stTable 6 0)) = true := by
  refine verifyStage_of_rows st_6_1 (fun m b => bell 6 m b (certified stTable 6 0)) 94 rfl ?_
  have h0 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 1 = true := every_lt_start st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))
  have h1 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 25 = true := every_append 25 h0 vst_6_1_c0.out rfl
  have h2 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 49 = true := every_append 49 h1 vst_6_1_c1.out rfl
  have h3 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 73 = true := every_append 73 h2 vst_6_1_c2.out rfl
  have h4 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 94 = true := every_append 94 h3 vst_6_1_c3.out rfl
  exact h4
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c0 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 46 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c1 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 70 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c2 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 94 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_6_2_c3 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 118 16 = true) := ⟨by decide +kernel⟩
theorem vst_6_2 : verifyStage (stTable 6 2) (fun m b => bellExact 7 m b (certified stTable 6 1)) = true := by
  refine verifyStage_of_rows st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1)) 134 rfl ?_
  have h0 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 46 = true := every_lt_start st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))
  have h1 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 70 = true := every_append 70 h0 vst_6_2_c0.out rfl
  have h2 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 94 = true := every_append 94 h1 vst_6_2_c1.out rfl
  have h3 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 118 = true := every_append 118 h2 vst_6_2_c2.out rfl
  have h4 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 134 = true := every_append 134 h3 vst_6_2_c3.out rfl
  exact h4
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c0 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 52 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c1 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 76 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c2 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 100 24 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def vst_7_1_c3 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 124 18 = true) := ⟨by decide +kernel⟩
theorem vst_7_1 : verifyStage (stTable 7 1) (fun m b => bellExact 7 m b (certified stTable 7 0)) = true := by
  refine verifyStage_of_rows st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0)) 142 rfl ?_
  have h0 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 52 = true := every_lt_start st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))
  have h1 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 76 = true := every_append 76 h0 vst_7_1_c0.out rfl
  have h2 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 100 = true := every_append 100 h1 vst_7_1_c1.out rfl
  have h3 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 124 = true := every_append 124 h2 vst_7_1_c2.out rfl
  have h4 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 142 = true := every_append 142 h3 vst_7_1_c3.out rfl
  exact h4
theorem hex8_all : ∀ r, 1 ≤ r → r ≤ 7 → ∀ m b, lookup (stTable r (8 - r)) m b ≤ envExact8 r m b := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine certified_exact8_le stTable 1 (fun j hj => ?_) vst_1_7
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact vst_1_1
    · exact vst_1_2
    · exact vst_1_3
    · exact vst_1_4
    · exact vst_1_5
    · exact vst_1_6
  · refine certified_exact8_le stTable 2 (fun j hj => ?_) vst_2_6
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj' with rfl | rfl | rfl | rfl | rfl
    · exact vst_2_1
    · exact vst_2_2
    · exact vst_2_3
    · exact vst_2_4
    · exact vst_2_5
  · refine certified_exact8_le stTable 3 (fun j hj => ?_) vst_3_5
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · exact vst_3_1
    · exact vst_3_2
    · exact vst_3_3
    · exact vst_3_4
  · refine certified_exact8_le stTable 4 (fun j hj => ?_) vst_4_4
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · exact vst_4_1
    · exact vst_4_2
    · exact vst_4_3
  · refine certified_exact8_le stTable 5 (fun j hj => ?_) vst_5_3
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · exact vst_5_1
    · exact vst_5_2
  · refine certified_exact8_le stTable 6 (fun j hj => ?_) vst_6_2
    have hj' : j = 0 := by omega
    rcases hj' with rfl
    · exact vst_6_1
  · refine certified_exact8_le stTable 7 (fun j hj => ?_) vst_7_1
    omega

def cut_159 : ℕ → ℕ
  | 1 => 1
  | 2 => 170
  | 3 => 208
  | 4 => 173
  | 5 => 189
  | 6 => 179
  | 7 => 193
  | _ => 0
def bd_159 : ℕ → ℕ
  | 1 => 1
  | 2 => 14
  | 3 => 34
  | 4 => 60
  | 5 => 85
  | 6 => 106
  | 7 => 129
  | _ => 0
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def hbd_159_chk : Holds (1 ≤ bellGap 1 1 159 (lookup st_1_7) ∧ 14 ≤ bellGap 1 170 159 (lookup st_2_6) ∧ 34 ≤ bellGap 1 208 159 (lookup st_3_5) ∧ 60 ≤ bellGap 1 173 159 (lookup st_4_4) ∧ 85 ≤ bellGap 1 189 159 (lookup st_5_3) ∧ 106 ≤ bellGap 1 179 159 (lookup st_6_2) ∧ 129 ≤ bellGap 1 193 159 (lookup st_7_1)) := ⟨by decide +kernel⟩
theorem hcut_159 : ∀ r, 1 ≤ r → r ≤ 7 → cut_159 r ≤ 512 := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem hbd_159 : ∀ r, 1 ≤ r → r ≤ 7 → bd_159 r ≤ bellGap (160 - 159) (cut_159 r) 159 (lookup (stTable r (8 - r))) := by
  intro r h1 h7; have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  obtain ⟨h1', h2', h3', h4', h5', h6', h7'⟩ := hbd_159_chk.out
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1'
  · exact h2'
  · exact h3'
  · exact h4'
  · exact h5'
  · exact h6'
  · exact h7'

-- ==================== V9 KERNEL SEARCH CHUNKS ====================

def F_159 : Nat := fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 159)
noncomputable def K4_159 := k4V9 (Nat.pow 2 1) (Nat.pow 2 14) (Nat.pow 2 34) (Nat.pow 2 60)
noncomputable def K5_159 := levelK K4_159 (Nat.pow 2 85)

def F_159_L6_130 : Nat := fcommon F_159 (Nat.pow 2 130)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_0 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_130 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_1 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_130 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_2 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 130) F_159_L6_130 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_130 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 130 → F_159_L6_130.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_130 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_0.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_1.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_2.out))

def F_159_L6_131 : Nat := fcommon F_159 (Nat.pow 2 131)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_3 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_131 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_4 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 127) F_159_L6_131 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_5 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 131) F_159_L6_131 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_131 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 131 → F_159_L6_131.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_131 (Nat.pow 2 a)) → False :=
  (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_3.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_4.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_5.out))

def F_159_L6_132 : Nat := fcommon F_159 (Nat.pow 2 132)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_6 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_132 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_7 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_132 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_8 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 131) F_159_L6_132 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_9 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 132) F_159_L6_132 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_132 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 132 → F_159_L6_132.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_132 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_6.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_7.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_8.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_9.out))

def F_159_L6_133 : Nat := fcommon F_159 (Nat.pow 2 133)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_10 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_133 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_11 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_133 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_12 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 131) F_159_L6_133 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_13 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 133) F_159_L6_133 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_133 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 133 → F_159_L6_133.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_133 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_10.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_11.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_12.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_13.out))

def F_159_L6_134 : Nat := fcommon F_159 (Nat.pow 2 134)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_14 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_134 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_15 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_134 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_16 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 130) F_159_L6_134 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_17 : Holds (levelK K5_159 (Nat.pow 2 130) (Nat.pow 2 134) F_159_L6_134 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_134 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 134 → F_159_L6_134.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_134 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_14.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_15.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_16.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_17.out))

def F_159_L6_135 : Nat := fcommon F_159 (Nat.pow 2 135)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_18 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_135 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_19 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 127) F_159_L6_135 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_20 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 131) F_159_L6_135 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_21 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 135) F_159_L6_135 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_135 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 135 → F_159_L6_135.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_135 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_18.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_19.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_20.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_21.out))

def F_159_L6_136 : Nat := fcommon F_159 (Nat.pow 2 136)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_22 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 119) F_159_L6_136 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_23 : Holds (levelK K5_159 (Nat.pow 2 119) (Nat.pow 2 125) F_159_L6_136 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_24 : Holds (levelK K5_159 (Nat.pow 2 125) (Nat.pow 2 130) F_159_L6_136 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_25 : Holds (levelK K5_159 (Nat.pow 2 130) (Nat.pow 2 134) F_159_L6_136 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_26 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 136) F_159_L6_136 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_136 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 136 → F_159_L6_136.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_136 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_22.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_23.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_24.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_25.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_26.out))

def F_159_L6_137 : Nat := fcommon F_159 (Nat.pow 2 137)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_27 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_137 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_28 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_137 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_29 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 131) F_159_L6_137 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_30 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 136) F_159_L6_137 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_31 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 137) F_159_L6_137 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_137 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 137 → F_159_L6_137.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_137 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_27.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_28.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_29.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_30.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_31.out))

def F_159_L6_138 : Nat := fcommon F_159 (Nat.pow 2 138)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_32 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_138 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_33 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_138 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_34 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 131) F_159_L6_138 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_35 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 134) F_159_L6_138 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_36 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 138) F_159_L6_138 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_138 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 138 → F_159_L6_138.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_138 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_32.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_33.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_34.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_35.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_36.out))

def F_159_L6_139 : Nat := fcommon F_159 (Nat.pow 2 139)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_37 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_139 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_38 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_139 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_39 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 131) F_159_L6_139 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_40 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 134) F_159_L6_139 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_41 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 138) F_159_L6_139 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_42 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 139) F_159_L6_139 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_139 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 139 → F_159_L6_139.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_139 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_37.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_38.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_39.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_40.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_41.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_42.out))

def F_159_L6_140 : Nat := fcommon F_159 (Nat.pow 2 140)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_43 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_140 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_44 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 125) F_159_L6_140 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_45 : Holds (levelK K5_159 (Nat.pow 2 125) (Nat.pow 2 129) F_159_L6_140 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_46 : Holds (levelK K5_159 (Nat.pow 2 129) (Nat.pow 2 133) F_159_L6_140 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_47 : Holds (levelK K5_159 (Nat.pow 2 133) (Nat.pow 2 136) F_159_L6_140 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_48 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 140) F_159_L6_140 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_140 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 140 → F_159_L6_140.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_140 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_43.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_44.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_45.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_46.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_47.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_48.out))

def F_159_L6_141 : Nat := fcommon F_159 (Nat.pow 2 141)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_49 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 122) F_159_L6_141 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_50 : Holds (levelK K5_159 (Nat.pow 2 122) (Nat.pow 2 127) F_159_L6_141 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_51 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 131) F_159_L6_141 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_52 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 135) F_159_L6_141 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_53 : Holds (levelK K5_159 (Nat.pow 2 135) (Nat.pow 2 139) F_159_L6_141 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_54 : Holds (levelK K5_159 (Nat.pow 2 139) (Nat.pow 2 141) F_159_L6_141 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_141 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 141 → F_159_L6_141.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_141 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_49.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_50.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_51.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_52.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_53.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_54.out))

def F_159_L6_142 : Nat := fcommon F_159 (Nat.pow 2 142)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_55 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_142 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_56 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 126) F_159_L6_142 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_57 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 130) F_159_L6_142 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_58 : Holds (levelK K5_159 (Nat.pow 2 130) (Nat.pow 2 133) F_159_L6_142 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_59 : Holds (levelK K5_159 (Nat.pow 2 133) (Nat.pow 2 136) F_159_L6_142 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_60 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 138) F_159_L6_142 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_61 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 141) F_159_L6_142 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_62 : Holds (levelK K5_159 (Nat.pow 2 141) (Nat.pow 2 142) F_159_L6_142 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_142 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 142 → F_159_L6_142.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_142 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_55.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_56.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_57.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_58.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_59.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_60.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_61.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_62.out))

def F_159_L6_143 : Nat := fcommon F_159 (Nat.pow 2 143)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_63 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 122) F_159_L6_143 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_64 : Holds (levelK K5_159 (Nat.pow 2 122) (Nat.pow 2 127) F_159_L6_143 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_65 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 131) F_159_L6_143 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_66 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 134) F_159_L6_143 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_67 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 137) F_159_L6_143 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_68 : Holds (levelK K5_159 (Nat.pow 2 137) (Nat.pow 2 141) F_159_L6_143 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_69 : Holds (levelK K5_159 (Nat.pow 2 141) (Nat.pow 2 143) F_159_L6_143 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_143 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 143 → F_159_L6_143.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_143 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_63.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_64.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_65.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_66.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_67.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_68.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_69.out))

def F_159_L6_144 : Nat := fcommon F_159 (Nat.pow 2 144)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_70 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_71 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 127) F_159_L6_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_72 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 131) F_159_L6_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_73 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 133) F_159_L6_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_74 : Holds (levelK K5_159 (Nat.pow 2 133) (Nat.pow 2 136) F_159_L6_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_75 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 138) F_159_L6_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_76 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 140) F_159_L6_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_77 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 143) F_159_L6_144 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_78 : Holds (levelK K5_159 (Nat.pow 2 143) (Nat.pow 2 144) F_159_L6_144 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_144 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 144 → F_159_L6_144.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_144 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_70.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_71.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_72.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_73.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_74.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_75.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_76.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_77.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_78.out))

def F_159_L6_145 : Nat := fcommon F_159 (Nat.pow 2 145)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_79 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_80 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 127) F_159_L6_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_81 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 130) F_159_L6_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_82 : Holds (levelK K5_159 (Nat.pow 2 130) (Nat.pow 2 133) F_159_L6_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_83 : Holds (levelK K5_159 (Nat.pow 2 133) (Nat.pow 2 135) F_159_L6_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_84 : Holds (levelK K5_159 (Nat.pow 2 135) (Nat.pow 2 138) F_159_L6_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_85 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 140) F_159_L6_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_86 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 143) F_159_L6_145 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_87 : Holds (levelK K5_159 (Nat.pow 2 143) (Nat.pow 2 145) F_159_L6_145 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_145 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 145 → F_159_L6_145.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_145 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_79.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_80.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_81.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_82.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_83.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_84.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_85.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_86.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_87.out))

def F_159_L6_146 : Nat := fcommon F_159 (Nat.pow 2 146)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_88 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_89 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 127) F_159_L6_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_90 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 131) F_159_L6_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_91 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 134) F_159_L6_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_92 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 136) F_159_L6_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_93 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 138) F_159_L6_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_94 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 140) F_159_L6_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_95 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 142) F_159_L6_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_96 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 145) F_159_L6_146 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_97 : Holds (levelK K5_159 (Nat.pow 2 145) (Nat.pow 2 146) F_159_L6_146 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_146 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 146 → F_159_L6_146.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_146 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_88.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_89.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_90.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_91.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_92.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_93.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_94.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_95.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_96.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_97.out))

def F_159_L6_147 : Nat := fcommon F_159 (Nat.pow 2 147)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_98 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_99 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 128) F_159_L6_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_100 : Holds (levelK K5_159 (Nat.pow 2 128) (Nat.pow 2 132) F_159_L6_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_101 : Holds (levelK K5_159 (Nat.pow 2 132) (Nat.pow 2 135) F_159_L6_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_102 : Holds (levelK K5_159 (Nat.pow 2 135) (Nat.pow 2 137) F_159_L6_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_103 : Holds (levelK K5_159 (Nat.pow 2 137) (Nat.pow 2 139) F_159_L6_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_104 : Holds (levelK K5_159 (Nat.pow 2 139) (Nat.pow 2 141) F_159_L6_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_105 : Holds (levelK K5_159 (Nat.pow 2 141) (Nat.pow 2 143) F_159_L6_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_106 : Holds (levelK K5_159 (Nat.pow 2 143) (Nat.pow 2 146) F_159_L6_147 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_107 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 147) F_159_L6_147 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_147 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 147 → F_159_L6_147.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_147 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_98.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_99.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_100.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_101.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_102.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_103.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_104.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_105.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_106.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_107.out))

def F_159_L6_148 : Nat := fcommon F_159 (Nat.pow 2 148)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_108 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_109 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_110 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 130) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_111 : Holds (levelK K5_159 (Nat.pow 2 130) (Nat.pow 2 133) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_112 : Holds (levelK K5_159 (Nat.pow 2 133) (Nat.pow 2 136) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_113 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 137) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_114 : Holds (levelK K5_159 (Nat.pow 2 137) (Nat.pow 2 139) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_115 : Holds (levelK K5_159 (Nat.pow 2 139) (Nat.pow 2 140) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_116 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 142) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_117 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 143) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_118 : Holds (levelK K5_159 (Nat.pow 2 143) (Nat.pow 2 146) F_159_L6_148 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_119 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 148) F_159_L6_148 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_148 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 148 → F_159_L6_148.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_148 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_108.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_109.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_110.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_111.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_112.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_113.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_114.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_115.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_116.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_117.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_118.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_119.out))

def F_159_L6_149 : Nat := fcommon F_159 (Nat.pow 2 149)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_120 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_121 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 128) F_159_L6_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_122 : Holds (levelK K5_159 (Nat.pow 2 128) (Nat.pow 2 133) F_159_L6_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_123 : Holds (levelK K5_159 (Nat.pow 2 133) (Nat.pow 2 136) F_159_L6_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_124 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 138) F_159_L6_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_125 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 140) F_159_L6_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_126 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 142) F_159_L6_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_127 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 144) F_159_L6_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_128 : Holds (levelK K5_159 (Nat.pow 2 144) (Nat.pow 2 147) F_159_L6_149 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_129 : Holds (levelK K5_159 (Nat.pow 2 147) (Nat.pow 2 149) F_159_L6_149 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_149 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 149 → F_159_L6_149.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_149 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_120.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_121.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_122.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_123.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_124.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_125.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_126.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_127.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_128.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_129.out))

def F_159_L6_150 : Nat := fcommon F_159 (Nat.pow 2 150)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_130 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_131 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 127) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_132 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 132) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_133 : Holds (levelK K5_159 (Nat.pow 2 132) (Nat.pow 2 136) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_134 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 139) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_135 : Holds (levelK K5_159 (Nat.pow 2 139) (Nat.pow 2 140) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_136 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 141) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_137 : Holds (levelK K5_159 (Nat.pow 2 141) (Nat.pow 2 143) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_138 : Holds (levelK K5_159 (Nat.pow 2 143) (Nat.pow 2 144) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_139 : Holds (levelK K5_159 (Nat.pow 2 144) (Nat.pow 2 145) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_140 : Holds (levelK K5_159 (Nat.pow 2 145) (Nat.pow 2 146) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_141 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 148) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_142 : Holds (levelK K5_159 (Nat.pow 2 148) (Nat.pow 2 149) F_159_L6_150 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_143 : Holds (levelK K5_159 (Nat.pow 2 149) (Nat.pow 2 150) F_159_L6_150 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_150 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 150 → F_159_L6_150.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_150 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_130.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_131.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_132.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_133.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_134.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_135.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_136.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_137.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_138.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_139.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_140.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_141.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_142.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_143.out))

def F_159_L6_151 : Nat := fcommon F_159 (Nat.pow 2 151)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_144 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 122) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_145 : Holds (levelK K5_159 (Nat.pow 2 122) (Nat.pow 2 128) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_146 : Holds (levelK K5_159 (Nat.pow 2 128) (Nat.pow 2 133) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_147 : Holds (levelK K5_159 (Nat.pow 2 133) (Nat.pow 2 137) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_148 : Holds (levelK K5_159 (Nat.pow 2 137) (Nat.pow 2 140) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_149 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 142) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_150 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 144) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_151 : Holds (levelK K5_159 (Nat.pow 2 144) (Nat.pow 2 145) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_152 : Holds (levelK K5_159 (Nat.pow 2 145) (Nat.pow 2 146) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_153 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 149) F_159_L6_151 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_154 : Holds (levelK K5_159 (Nat.pow 2 149) (Nat.pow 2 151) F_159_L6_151 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_151 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 151 → F_159_L6_151.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_151 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_144.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_145.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_146.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_147.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_148.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_149.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_150.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_151.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_152.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_153.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_154.out))

def F_159_L6_152 : Nat := fcommon F_159 (Nat.pow 2 152)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_155 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_156 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_157 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 130) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_158 : Holds (levelK K5_159 (Nat.pow 2 130) (Nat.pow 2 134) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_159 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 137) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_160 : Holds (levelK K5_159 (Nat.pow 2 137) (Nat.pow 2 140) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_161 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 142) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_162 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 144) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_163 : Holds (levelK K5_159 (Nat.pow 2 144) (Nat.pow 2 145) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_164 : Holds (levelK K5_159 (Nat.pow 2 145) (Nat.pow 2 146) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_165 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 147) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_166 : Holds (levelK K5_159 (Nat.pow 2 147) (Nat.pow 2 148) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_167 : Holds (levelK K5_159 (Nat.pow 2 148) (Nat.pow 2 150) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_168 : Holds (levelK K5_159 (Nat.pow 2 150) (Nat.pow 2 151) F_159_L6_152 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_169 : Holds (levelK K5_159 (Nat.pow 2 151) (Nat.pow 2 152) F_159_L6_152 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_152 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 152 → F_159_L6_152.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_152 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_155.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_156.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_157.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_158.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_159.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_160.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_161.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_162.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_163.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_164.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_165.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_166.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_167.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_168.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_169.out))

def F_159_L6_153 : Nat := fcommon F_159 (Nat.pow 2 153)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_170 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_171 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 127) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_172 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 132) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_173 : Holds (levelK K5_159 (Nat.pow 2 132) (Nat.pow 2 136) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_174 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 139) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_175 : Holds (levelK K5_159 (Nat.pow 2 139) (Nat.pow 2 142) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_176 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 144) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_177 : Holds (levelK K5_159 (Nat.pow 2 144) (Nat.pow 2 146) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_178 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 147) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_179 : Holds (levelK K5_159 (Nat.pow 2 147) (Nat.pow 2 148) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_180 : Holds (levelK K5_159 (Nat.pow 2 148) (Nat.pow 2 149) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_181 : Holds (levelK K5_159 (Nat.pow 2 149) (Nat.pow 2 150) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_182 : Holds (levelK K5_159 (Nat.pow 2 150) (Nat.pow 2 152) F_159_L6_153 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_183 : Holds (levelK K5_159 (Nat.pow 2 152) (Nat.pow 2 153) F_159_L6_153 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_153 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 153 → F_159_L6_153.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_153 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_170.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_171.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_172.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_173.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_174.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_175.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_176.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_177.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_178.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_179.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_180.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_181.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_182.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_183.out))

def F_159_L6_154 : Nat := fcommon F_159 (Nat.pow 2 154)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_184 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 116) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_185 : Holds (levelK K5_159 (Nat.pow 2 116) (Nat.pow 2 120) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_186 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 123) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_187 : Holds (levelK K5_159 (Nat.pow 2 123) (Nat.pow 2 125) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_188 : Holds (levelK K5_159 (Nat.pow 2 125) (Nat.pow 2 127) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_189 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 129) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_190 : Holds (levelK K5_159 (Nat.pow 2 129) (Nat.pow 2 131) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_191 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 133) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_192 : Holds (levelK K5_159 (Nat.pow 2 133) (Nat.pow 2 134) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_193 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 135) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_194 : Holds (levelK K5_159 (Nat.pow 2 135) (Nat.pow 2 136) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_195 : Holds (levelK K5_159 (Nat.pow 2 136) (Nat.pow 2 137) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_196 : Holds (levelK K5_159 (Nat.pow 2 137) (Nat.pow 2 138) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_197 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 139) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_198 : Holds (levelK K5_159 (Nat.pow 2 139) (Nat.pow 2 140) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_199 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 141) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_200 : Holds (levelK K5_159 (Nat.pow 2 141) (Nat.pow 2 142) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_201 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 143) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_202 : Holds (levelK K5_159 (Nat.pow 2 143) (Nat.pow 2 144) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_203 : Holds (levelK K5_159 (Nat.pow 2 144) (Nat.pow 2 145) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_204 : Holds (levelK K5_159 (Nat.pow 2 145) (Nat.pow 2 146) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_205 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 147) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_206 : Holds (levelK K5_159 (Nat.pow 2 147) (Nat.pow 2 148) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_207 : Holds (levelK K5_159 (Nat.pow 2 148) (Nat.pow 2 149) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_208 : Holds (levelK K5_159 (Nat.pow 2 149) (Nat.pow 2 150) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_209 : Holds (levelK K5_159 (Nat.pow 2 150) (Nat.pow 2 151) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_210 : Holds (levelK K5_159 (Nat.pow 2 151) (Nat.pow 2 152) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_211 : Holds (levelK K5_159 (Nat.pow 2 152) (Nat.pow 2 153) F_159_L6_154 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_212 : Holds (levelK K5_159 (Nat.pow 2 153) (Nat.pow 2 154) F_159_L6_154 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_154 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 154 → F_159_L6_154.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_154 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_184.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_185.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_186.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_187.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_188.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_189.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_190.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_191.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_192.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_193.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_194.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_195.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_196.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_197.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_198.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_199.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_200.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_201.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_202.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_203.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_204.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_205.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_206.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_207.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_208.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_209.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_210.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_211.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_212.out))

def F_159_L6_155 : Nat := fcommon F_159 (Nat.pow 2 155)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_213 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 121) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_214 : Holds (levelK K5_159 (Nat.pow 2 121) (Nat.pow 2 127) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_215 : Holds (levelK K5_159 (Nat.pow 2 127) (Nat.pow 2 131) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_216 : Holds (levelK K5_159 (Nat.pow 2 131) (Nat.pow 2 135) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_217 : Holds (levelK K5_159 (Nat.pow 2 135) (Nat.pow 2 138) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_218 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 140) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_219 : Holds (levelK K5_159 (Nat.pow 2 140) (Nat.pow 2 142) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_220 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 144) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_221 : Holds (levelK K5_159 (Nat.pow 2 144) (Nat.pow 2 146) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_222 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 147) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_223 : Holds (levelK K5_159 (Nat.pow 2 147) (Nat.pow 2 148) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_224 : Holds (levelK K5_159 (Nat.pow 2 148) (Nat.pow 2 149) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_225 : Holds (levelK K5_159 (Nat.pow 2 149) (Nat.pow 2 150) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_226 : Holds (levelK K5_159 (Nat.pow 2 150) (Nat.pow 2 151) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_227 : Holds (levelK K5_159 (Nat.pow 2 151) (Nat.pow 2 153) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_228 : Holds (levelK K5_159 (Nat.pow 2 153) (Nat.pow 2 154) F_159_L6_155 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_229 : Holds (levelK K5_159 (Nat.pow 2 154) (Nat.pow 2 155) F_159_L6_155 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_155 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 155 → F_159_L6_155.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_155 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_213.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_214.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_215.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_216.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_217.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_218.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_219.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_220.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_221.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_222.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_223.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_224.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_225.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_226.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_227.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_228.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_229.out))

def F_159_L6_156 : Nat := fcommon F_159 (Nat.pow 2 156)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_230 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 120) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_231 : Holds (levelK K5_159 (Nat.pow 2 120) (Nat.pow 2 126) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_232 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 130) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_233 : Holds (levelK K5_159 (Nat.pow 2 130) (Nat.pow 2 134) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_234 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 137) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_235 : Holds (levelK K5_159 (Nat.pow 2 137) (Nat.pow 2 139) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_236 : Holds (levelK K5_159 (Nat.pow 2 139) (Nat.pow 2 141) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_237 : Holds (levelK K5_159 (Nat.pow 2 141) (Nat.pow 2 143) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_238 : Holds (levelK K5_159 (Nat.pow 2 143) (Nat.pow 2 145) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_239 : Holds (levelK K5_159 (Nat.pow 2 145) (Nat.pow 2 147) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_240 : Holds (levelK K5_159 (Nat.pow 2 147) (Nat.pow 2 148) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_241 : Holds (levelK K5_159 (Nat.pow 2 148) (Nat.pow 2 149) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_242 : Holds (levelK K5_159 (Nat.pow 2 149) (Nat.pow 2 150) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_243 : Holds (levelK K5_159 (Nat.pow 2 150) (Nat.pow 2 151) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_244 : Holds (levelK K5_159 (Nat.pow 2 151) (Nat.pow 2 152) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_245 : Holds (levelK K5_159 (Nat.pow 2 152) (Nat.pow 2 153) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_246 : Holds (levelK K5_159 (Nat.pow 2 153) (Nat.pow 2 154) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_247 : Holds (levelK K5_159 (Nat.pow 2 154) (Nat.pow 2 155) F_159_L6_156 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_248 : Holds (levelK K5_159 (Nat.pow 2 155) (Nat.pow 2 156) F_159_L6_156 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_156 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 156 → F_159_L6_156.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_156 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_230.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_231.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_232.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_233.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_234.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_235.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_236.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_237.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_238.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_239.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_240.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_241.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_242.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_243.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_244.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_245.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_246.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_247.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_248.out))

def F_159_L6_129 : Nat := fcommon F_159 (Nat.pow 2 129)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_249 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 110) F_159_L6_129 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_250 : Holds (levelK K5_159 (Nat.pow 2 110) (Nat.pow 2 114) F_159_L6_129 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_251 : Holds (levelK K5_159 (Nat.pow 2 114) (Nat.pow 2 118) F_159_L6_129 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_252 : Holds (levelK K5_159 (Nat.pow 2 118) (Nat.pow 2 122) F_159_L6_129 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_253 : Holds (levelK K5_159 (Nat.pow 2 122) (Nat.pow 2 126) F_159_L6_129 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_254 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 129) F_159_L6_129 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_129 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 129 → F_159_L6_129.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_129 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_249.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_250.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_251.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_252.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_253.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_254.out))

def F_159_L6_157 : Nat := fcommon F_159 (Nat.pow 2 157)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_255 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 110) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_256 : Holds (levelK K5_159 (Nat.pow 2 110) (Nat.pow 2 114) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_257 : Holds (levelK K5_159 (Nat.pow 2 114) (Nat.pow 2 118) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_258 : Holds (levelK K5_159 (Nat.pow 2 118) (Nat.pow 2 122) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_259 : Holds (levelK K5_159 (Nat.pow 2 122) (Nat.pow 2 126) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_260 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 130) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_261 : Holds (levelK K5_159 (Nat.pow 2 130) (Nat.pow 2 134) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_262 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 138) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_263 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 142) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_264 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 146) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_265 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 150) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_266 : Holds (levelK K5_159 (Nat.pow 2 150) (Nat.pow 2 154) F_159_L6_157 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_267 : Holds (levelK K5_159 (Nat.pow 2 154) (Nat.pow 2 157) F_159_L6_157 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_157 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 157 → F_159_L6_157.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_157 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_255.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_256.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_257.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_258.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_259.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_260.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_261.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_262.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_263.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_264.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_265.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_266.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_267.out))

def F_159_L6_158 : Nat := fcommon F_159 (Nat.pow 2 158)
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_268 : Holds (levelK K5_159 (Nat.pow 2 106) (Nat.pow 2 110) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_269 : Holds (levelK K5_159 (Nat.pow 2 110) (Nat.pow 2 114) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_270 : Holds (levelK K5_159 (Nat.pow 2 114) (Nat.pow 2 118) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_271 : Holds (levelK K5_159 (Nat.pow 2 118) (Nat.pow 2 122) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_272 : Holds (levelK K5_159 (Nat.pow 2 122) (Nat.pow 2 126) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_273 : Holds (levelK K5_159 (Nat.pow 2 126) (Nat.pow 2 130) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_274 : Holds (levelK K5_159 (Nat.pow 2 130) (Nat.pow 2 134) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_275 : Holds (levelK K5_159 (Nat.pow 2 134) (Nat.pow 2 138) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_276 : Holds (levelK K5_159 (Nat.pow 2 138) (Nat.pow 2 142) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_277 : Holds (levelK K5_159 (Nat.pow 2 142) (Nat.pow 2 146) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_278 : Holds (levelK K5_159 (Nat.pow 2 146) (Nat.pow 2 150) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_279 : Holds (levelK K5_159 (Nat.pow 2 150) (Nat.pow 2 154) F_159_L6_158 false = false) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in
def ch_280 : Holds (levelK K5_159 (Nat.pow 2 154) (Nat.pow 2 158) F_159_L6_158 false = false) := ⟨by decide +kernel⟩

theorem rej_159_L5_158 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 106 ≤ a → a < 158 → F_159_L6_158.testBit (1450 + a) = true → St A 160 159 5 a (fcommon F_159_L6_158 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_268.out) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_269.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_270.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_271.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_272.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_273.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_274.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_275.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_276.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_277.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_278.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_279.out)) (R_range_all (k5V9_complete c) (k5V9_mono _ _ _ _ _) ch_280.out))

theorem rej_159_L6_0 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ∀ a, 129 ≤ a → a < 159 → F_159.testBit (1450 + a) = true → St A 160 159 6 a (fcommon F_159 (Nat.pow 2 a)) → False :=
  (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (split_range (single_step c (by decide) (rej_159_L5_129 c)) (single_step c (by decide) (rej_159_L5_130 c))) (single_step c (by decide) (rej_159_L5_131 c))) (single_step c (by decide) (rej_159_L5_132 c))) (single_step c (by decide) (rej_159_L5_133 c))) (single_step c (by decide) (rej_159_L5_134 c))) (single_step c (by decide) (rej_159_L5_135 c))) (single_step c (by decide) (rej_159_L5_136 c))) (single_step c (by decide) (rej_159_L5_137 c))) (single_step c (by decide) (rej_159_L5_138 c))) (single_step c (by decide) (rej_159_L5_139 c))) (single_step c (by decide) (rej_159_L5_140 c))) (single_step c (by decide) (rej_159_L5_141 c))) (single_step c (by decide) (rej_159_L5_142 c))) (single_step c (by decide) (rej_159_L5_143 c))) (single_step c (by decide) (rej_159_L5_144 c))) (single_step c (by decide) (rej_159_L5_145 c))) (single_step c (by decide) (rej_159_L5_146 c))) (single_step c (by decide) (rej_159_L5_147 c))) (single_step c (by decide) (rej_159_L5_148 c))) (single_step c (by decide) (rej_159_L5_149 c))) (single_step c (by decide) (rej_159_L5_150 c))) (single_step c (by decide) (rej_159_L5_151 c))) (single_step c (by decide) (rej_159_L5_152 c))) (single_step c (by decide) (rej_159_L5_153 c))) (single_step c (by decide) (rej_159_L5_154 c))) (single_step c (by decide) (rej_159_L5_155 c))) (single_step c (by decide) (rej_159_L5_156 c))) (single_step c (by decide) (rej_159_L5_157 c))) (single_step c (by decide) (rej_159_L5_158 c)))

theorem refute_M_159 {A : Finset ℕ} (c : Ctx A 160 159 bd_159) :
    ¬ St A 160 159 7 159 F_159 :=
  start_range c (rej_159_L6_0 c)

theorem solve_M_159 {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hNA : 160 ∈ A)
    (hMA : 159 ∈ A.erase 160) (hMle : ∀ x ∈ A.erase 160, x ≤ 159) (hc : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute (st := stTable) (cut := cut_159) (bd := bd_159)
    hA hNA hMA hMle hc (by decide) (by decide) hcut_159 hex8_all hbd_159 refute_M_159

end OMA.SumDistinct9Fast

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro A hA hNA hMA hc _ _ _
  have hMle : ∀ x ∈ A.erase 160, x ≤ 159 := by
    intro x hx
    have hle := (Finset.mem_Icc.mp (hA (Finset.mem_of_mem_erase hx))).2
    have hne := (Finset.mem_erase.mp hx).1
    omega
  exact OMA.SumDistinct9Fast.solve_M_159 hA hNA (Finset.mem_erase.mpr ⟨by decide, hMA⟩) hMle hc

