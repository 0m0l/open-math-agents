import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H3.R1.H1.R1
-- Credit: @aren209
-- H2 := ∀ A : Finset ℕ, A ⊆ Icc 1 159 → 159 ∈ A → (∃ y ∈ A.erase 159, 146 ≤ y) → (∀ y ∈ A.erase 159, y ≤ 147) → A.card = 9 → 87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card → ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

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
  refine ⟨fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (hBA hx))).1, hBM x hx⟩, ?_⟩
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
  have hVle : ∀ x ∈ V, x ≤ M := fun x hx => hU x (mem_of_mem_erase hx)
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
  have hwM : w ≤ M := hMle w (mem_of_mem_erase (hB (max'_mem B hne)))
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
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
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
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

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
  have ha2A : a2 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))
  have ha2lt : a2 < hi := hlt a2 ha2B
  let B1 := B.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B, hcard]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B1
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B a1 ha1B) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans hBA) hB1ne (by omega); rwa [hB1card] at this
  have ha1P' : a1 ∉ insert a2 P := by
    intro hm; rcases mem_insert.mp hm with h | hp
    · omega
    · exact disjoint_left.mp hdis ha1B hp
  have ha1A : a1 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))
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
  have ha3A : a3 ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA ha3B))
  have ha3lt : a3 < hi := hlt a3 ha3B
  have ha3bd : bd 3 ≤ a3 := by
    have := c.2.2.2.2 B hBA hne (by omega); rwa [hcard] at this
  let B2 := B.erase a3
  have hB2card : B2.card = 2 := by rw [card_erase_of_mem ha3B, hcard]
  have hB2ne : B2.Nonempty := card_pos.mp (by omega)
  let a2 := B2.max' hB2ne
  have ha2B2 : a2 ∈ B2 := max'_mem B2 hB2ne
  have ha2B : a2 ∈ B := mem_of_mem_erase ha2B2
  have ha2lt : a2 < a3 := lt_of_le_of_ne (le_max' B a2 ha2B) (mem_erase.mp ha2B2).1
  have ha2bd : bd 2 ≤ a2 := by
    have := c.2.2.2.2 B2 ((erase_subset _ _).trans hBA) hB2ne (by omega); rwa [hB2card] at this
  let B1 := B2.erase a2
  have hB1card : B1.card = 1 := by rw [card_erase_of_mem ha2B2, hB2card]
  have hB1ne : B1.Nonempty := card_pos.mp (by omega)
  let a1 := B1.max' hB1ne
  have ha1B1 : a1 ∈ B1 := max'_mem B1 hB1ne
  have ha1B2 : a1 ∈ B2 := mem_of_mem_erase ha1B1
  have ha1B : a1 ∈ B := mem_of_mem_erase ha1B2
  have ha1lt : a1 < a2 := lt_of_le_of_ne (le_max' B2 a1 ha1B2) (mem_erase.mp ha1B1).1
  have ha1bd : bd 1 ≤ a1 := by
    have := c.2.2.2.2 B1 ((erase_subset _ _).trans ((erase_subset _ _).trans hBA)) hB1ne (by omega)
    rwa [hB1card] at this
  let U3 := Nat.land (Nat.shiftRight W3 160) MASK482
  have hU3 : FreeSoundAt 160 160 320 P U3 :=
    free_crop hF (by omega) (by omega) (by omega) (by omega) (by omega) MASK482_eq
  have hb1_a1 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a1 = true :=
    opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha1B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
  have hb1_a2 : (Nat.land (Nat.shiftRight U3 160) (Nat.sub (2^hi) (2^(bd 1)))).testBit a2 = true :=
    opts_bit_at (by omega) (by omega) (free_allowed_at c.1 hPA hU3 (disjoint_left.mp hdis ha2B) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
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
          opts_bit_at ha1bd (by omega) (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha1B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha1B))) (by omega))
        have hok1_a2 : (Nat.land (Nat.shiftRight (fcommon U3 (2^a3)) 160) (Nat.sub (2^a3) (2^(bd 1)))).testBit a2 = true :=
          opts_bit_at (by omega) ha2lt (free_allowed_at c.1 hPA' hU3' (by intro hm; rcases mem_insert.mp hm with h | hp; omega; exact disjoint_left.mp hdis ha2B hp) (mem_of_mem_erase (mem_of_mem_erase (hBA ha2B))) (by omega))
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
            · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
                (disjoint_left.mp hdis (mem_of_mem_erase hx))
            · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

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
  have hMN : M ≠ N := (mem_erase.mp hMA).1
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
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl
  · intro x hx
    exact lt_of_le_of_ne (hMle x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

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
  have h1 := (mem_Icc.mp (hA (mem_of_mem_erase hy))).2
  have h2 := (mem_erase.mp hy).1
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
  have hMN : M < N := lt_of_le_of_ne (mem_Icc.mp (hA (mem_of_mem_erase hMA))).2 (mem_erase.mp hMA).1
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
  have hMN : M ≠ N := (mem_erase.mp hMA).1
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
    · exact (mem_erase.mp hx).1 rfl
    · rw [mem_singleton] at hN; subst hN; exact (mem_erase.mp (mem_of_mem_erase hx)).1 rfl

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
  have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase (hBA haB))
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
  · refine disjoint_left.mpr fun x hx hp => (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx; exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

end OMA.SumDistinct9Fast

open OMA.SumDistinct9Fast
open Finset

def st_1_1 : ℕ × ℕ × ℕ × ℕ := (1, 4, 144, 0x101010101010101010101010101010f01000000000000000000000000000000000000010101010101010101010101010101011002)
def st_1_2 : ℕ × ℕ × ℕ × ℕ := (1, 8, 144, 0x10101010101010101010101010d01000000000000000000000000000000000000000001010101010101010101010101010e03000000000000000000000000000000020103000101010101010101010101010101010f04000000000000000000000000000000000000010101010101010101010101010101011003)
def st_1_3 : ℕ × ℕ × ℕ × ℕ := (1, 16, 144, 0x1010101010101010801000000000000000000000000000000000000000000000000000001010101010101010803000000000000000000000000000000000000000000000000000001010101010101030804000000000000000000000000000000020105000000000001010101010101010101010b06000000000000000000000000000000000000000001010101010101010101010101010e07000000000000000000000000000000020107000101010101010101010101010101030f06000000000000000000000000000000020107000001010101010101010101010101010e07000000000000000000000000000000000000010101010101010101010101010101011004)
def st_1_4 : ℕ × ℕ × ℕ × ℕ := (1, 32, 144, 0x1010101010101070100000000000000000000000000000000000000000000000000000001010101010101070300000000000000000000000000000000000000000000000000000000010101010101060500000000000000000000000000000004010500000000000000000101010101010103080600000000000000000000000000000002010700000000000000000001010101010101070800000000000000000000000000000000000000000000000000000001010101010101070900000000000000000000000000000000000000000000000000000101010101010103080a00000000000000000000000000000002010b00000000000000000000010101010101060b00000000000000000000000000000406020a00000000000000000001010101010305070b00000000000000000000000000000204020c00000000000000000101010101010103080c00000000000000000000000000000002010d000000000000010101010101010101010a0d000000000000000000000000000000000000000000000101010101010101010101010c0d00000000000000000000000000000002010d000001010101010101010101010101030e0c00000000000000000000000002020204040a000100000101010101010101010101030f0b00000000000000000000000000000002010b000001010101010101010101010101010e0a000000000000000000000000000000000000010101010101010101010101010101011005)
def st_1_5 : ℕ × ℕ × ℕ × ℕ := (1, 62, 128, 0x1010203000000000000000000000000000000000000000000000000000001010101040500000000000000000000000000000000000000000000000101010101010507060000000000000000000000000004010700000000000000010101010101030708000000000000000000000000000201090000000000000000000001010101040a000000000000000000000000000000000000000000000000000001010101040b000000000000000000000000000000000000000000000000000001010101040d0000000000000000000000000004010d0000000000000000000001010103040e0000000000000000000000000002010f0000000000000000000101010101050f0000000000000000000000000000000000000000000000000001010101050510000000000000000000000004060a030f00000000000000010101010305090710000000000000000000000002040803110000000000000000010101010105061200000000000000000000000004060212000000000000000101010101030507130000000000000000000000000204021400000000000001010101010101030814000000000000000000000000000201150000000000000000010101010101061500000000000000000000000000000000000000000000000101010101010107150000000000000000000000000000000000000000000000010101010101030716000000000000000000000000000201170000000000000000000001010101041700000000000000000000000004060216000000000000000000000101030504170000000000000000000000020204031700000000000000000001010303030516000000000000000002020204080a0614000000000000000101010103070907150000000000000000000000000406021600000000000000010101010305070716000000000000000000000002040603170000000000000000010101010305061700000000000000000000020202040416000000000000000101010101010307170000000000000000000000000002011700000000010101010101010101010a160000000000000000000000000000000000000101010101010101010101010c150000000000000000000000000002011501000000000000000000010101030e140000000000000000000002020204041200000000010101010101030303050a0f00000000000000000000020202040410000000000000000000000101010304100000000000000000000000000002010f0000000000000001010101010101070d000000000000000000000000000000000000000000000001010101010101070b)
def st_1_6 : ℕ × ℕ × ℕ × ℕ := (13, 102, 72, 0x5011600000000000406021600010103050b0f061500000002040a0e04160101010101090d07170000000000060a021800000000000105021a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001301240000000000001001250000000000000f012600000000000c10022600000000070b0f03270000000006080c03280000000507090d04280000020204060a05290001010303030706290002020204080a062801010101030709072900000000000406022a01000001030507072a00000000020406032b00000000000103022c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050123000000000000040124000000000001030224000000000000020123010101010101010721000000000000000000000000000000010125)
def st_1_7 : ℕ × ℕ × ℕ × ℕ := (63, 163, 72, 0x22013900000000001b1f023a00000000141a1e033b0000000d11171b043c000a0c10141a1e063c05090b0d13171d073d0206080c10161a073e010507090d1317073f0406080a0e141a073f000305070b1117064000000004040c10044100000303070d11054100000002040a0e04420000000000090d024300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0f024b00000000080c0e034c0000000005090b034d00000000060a0c034d00000000000709024e00000000000406024e00000003050709044d00000000040608034e00000000030507034e00000000000204024e000000000000010150)
def st_1_8 : ℕ × ℕ × ℕ × ℕ := (0, 0, 16, 0x0)
def st_2_1 : ℕ × ℕ × ℕ × ℕ := (1, 8, 136, 0x101010101010101080100000000000002020202020202020209020000000002020202020202020202020b0300000000000000000000000000000301030101010101010101010101010101010f040202020202020202020202020202020f040202020202020202020202020202020f03)
def st_2_2 : ℕ × ℕ × ℕ × ℕ := (1, 16, 136, 0x10101010101010701000000000000000202020202020202080200000000000000020202020202020208030000000000000000000000000000000000000000000000000101010101010104080400000000000000020202020202020208050000000000000002020202020202030806000000000000000000000000000304020600000000000001010101010101010409070000000000020202020202020202040a070000020202020202020202020202050d0600000000000000000000000000000301070101010101010101010101010101010f070202020202020202020202020202020f060202020202020202020202020202020f04)
def st_2_3 : ℕ × ℕ × ℕ × ℕ := (1, 32, 136, 0x10101010105010000000000000000000002020202020502000000000000000000000202020202050300000000000000000000000000000000000000000000000000000001010101010505000000000000000000000202020205050500000000000000000000020202020305060000000000000000000000000000040107000000000000000000000101010104050800000000000000000202020202020607080000000000000002020202020203060809000000000000000000000000000304020a000000000000000101010101010406080a000000000000000000020202020204060b000000000000000000020202020202060b000000000000000000000000000609020a000000000000000001010101010407070b000000000000000002020202020205070c000000000000000202020202030303080c000000000000000000000000030304030d000000000000000000010101010405060d000000000000000202020202020506080c000000000000000002020202020306070d000000000000000000000000030306030d0000000000010101010101010404060a0c0000020202020202020202040404070d0a0000000202020202020202020202050c0b000000000000000000000000000003010b0101000000010101010101010101010f0a0000000000020202020202020202020a080000020202020202020202020202020d05)
def st_2_4 : ℕ × ℕ × ℕ × ℕ := (1, 58, 120, 0x206020600000000000000000000000004010700000000000000000001010105040800000000000000000202020205050900000000000000000202020203050a00000000000000000000000408020a00000000000000000101010408050b00000000000000000002020206040c00000000000000000002020306040d00000000000000000000030408030d00000000000000000001010406040e00000000000000000002020204040f00000000000000000202020202050f00000000000000000000000000000000000000000000000001010107041000000000000000000202050b0e050f0000000000000000020203090c05100000000000000000000004070a03110000000000000000000104050804120000000000000000020205050605120000000000000000000303030704130000000000000000000303040704140000000000000000010104050905140000000000000000020202020605150000000000000000020202060905150000000000000000000407080c04140000000000000101010405080c07150000000000000202020205050907160000000000020202030303070c08160000000000000000030304070a051700000000000000000004040708041700000000000000000205060a0c05160000000000000000020305080a051700000000000000000000060608031700000000000000000004060606041600000000000002040404070d10071400000000000000020202050b0e06150000000000000000000000060902160000000000000101010104070a0716000000000000000000020205080417000000000000000000030303060417000000000000000003030404040516000000000000000001010404050517000000000000000000000205060317000000000000000000030306070416000000000000030304040407080714000000000000000104040405080615000000000000020202020405080715000000000202020202020505080914000000000000000303030606080612010101010101040404060606090d0f000002020202020202040404070b10000200000000020202020202050c1000000000000000000000000003010f00000000000000000101010101050d00000000020202020202020202090a020202020202020202020202020d06)
def st_2_5 : ℕ × ℕ × ℕ × ℕ := (7, 90, 72, 0xb011d0000000000040b021e0000000105090e041e0000020205090c051f00000003070a0b041f000007080b1014051e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010012a0000080c0f101405280000080c0d1014052900040509000d11062a020000000a0e14072a00000000080c11032b000000070a0a0e042b000008080b0f14052a00000000000606022e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070a021e0000040407070a051c00020202050505061c00000000000303021e000000000000010120)
def st_2_6 : ℕ × ℕ × ℕ × ℕ := (46, 133, 56, 0x13191e0348000c11151a0449091014181b05490013171a1b04481a1b1f2428054600181f242804470000151c21034900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180149000014181e034800000e1218034900000f13180349000e11111504480f1215191e054600000d101403480000000b0b024a)
def st_2_7 : ℕ × ℕ × ℕ × ℕ := (0, 0, 16, 0x0)
def st_3_1 : ℕ × ℕ × ℕ × ℕ := (1, 16, 232, 0x101010101010101010101010c010000000000000000000000000000020202020202020202020202020d020000000000000000000000000000030303030303030303030303030d030000000000000000000000000000000303030303030303030303030c040000000000000000000000000000040404040404040404040404040d040000000000000000000000000000040404040404040404040404050d050000000000000000000000000000000303030303030303030303050c0600000000000000000000000000000000000000000000000000040602060000000000000000000000000001010101010101010101010101050e07000000000000000000000002020202020202020202020202020206100700000000000000030303030303030303030303030303030303060614060000000000000303030303030303030303030303030303030303031507000000000000040404040404040404040404040404040404040404150700000000040404040404040404040404040404040404040404040417060303030303030303030303030303030303030303030303030303031b04)
def st_3_2 : ℕ × ℕ × ℕ × ℕ := (1, 32, 232, 0x1010101010101070100000000000000000000000000000000000000000202020202020207020000000000000000000000000000000000000000030303030303030703000000000000000000000000000000000000000003030303030303070400000000000000000000000000000000000000000404040404040407050000000000000000000000000000000000000004040404040404050805000000000000000000000000000000000000030303030303030306090600000000000000000000000000000000000000000000000000000601070000000000000000000000000000000001010101010101010101050b080000000000000000000000000000020202020202020202020202080d080000000000000000000000000000030303030303030303030303070d090000000000000000000000000000000003030303030303030304040b0a0000000000000000000000000000000004040404040404040405090b0a0000000000000000000000000000000004040404040404040505060b0b0000000000000000000000000000000003030303030303050606090b0b000000000000000000000000000000000000000000040606060a0a060a0000000000000000000000000000010101010101010105070707070d0b0000000000000000000000000000000002020202020202060707080b0c0000000000000000000000000000000003030303030303060608090b0c0000000000000000000000000000000003030303030303030307090b0d0000000000000000000000000000000004040404040404040407090b0d00000000000000000000000000000404040404040404040404080a0d0c0000000000000000000000000000030303030303030303030305090d0d000000000000000000000000000000000000000000000000040408030d000000000000000000000001010101010101010101010101050509100c000000000000000002020202020202020202020202020206060909130a000000000000000303030303030303030303030303030303030606140b000000000000030303030303030303030303030303030303030303150b000000000000040404040404040404040404040404040404040404150a00000000040404040404040404040404040404040404040404040417080303030300030303030303030303030303030303030303030303031b05)
def st_3_3 : ℕ × ℕ × ℕ × ℕ := (1, 62, 184, 0x301030000000000000000000000000000000000000003030204000000000000000000000000000000000000040404030500000000000000000000000000000000000404040404060000000000000000000000000000000303030303060606000000000000000000000000000000000000000007010700000000000000000000000000000101010101010707080000000000000000000000000000020202020202060709000000000000000000000000000003030303030303070a00000000000000000000000000000303030303040a070a000000000000000000000000000004040404040509070b000000000000000000000000000004040404040506070c000000000000000000000000000003030303030607070d00000000000000000000000000000000000006070c030d000000000000000000000000000000000101050809050e000000000000000000000000000000000202020809050f00000000000000000000000000000000030307090c050f0000000000000000000000000000000003040409090510000000000000000000000000000000040405090a0e061000000000000000000000000000000505060a0b0e0f070f0000000000000000000000000000050606090b0b0c07100000000000000000000000000000040606060a0a0d071100000000000000000000000000000105070707070d0712000000000000000000000000000002060707080c0f071200000000000000000000000000000303060608090f071300000000000000000000000000000303030307090d071400000000000000000000000000040404040407090f081400000000000000000000000000040404040404040a081500000000000000000000000303030303030303090d0a150000000000000000000000000000000000060a0c120414000000000000000001010101010101010105070b110d1500000000000000000000000202020202020206060c0a1600000000000000000000000003030303030303090f091600000000000000000000000000030303040404080c08170000000000000000000000000404040404050509090917000000000000000000000000040505050506060e120916000000000000000000000000000505060606070b0f0817000000000000000000000000040406060707080b0c0917000000000000000000000001050507070808090f120a16000000000000000002020206060808090c0f0f13130d1400000000000000000303030303060609090c0c10100d15000000000000000000000003030303070909090d0d0a1600000000000000000000000004040404080a0a0a0a09160000000000000000000000000004050505090a0a0b0817000000000000000000000000030505060609090b0c091700000000000000000000000004060606060a0a0c0d0916000000000000000000000000000505070707070b0d0817000000000000000000000000020206060707070b0d0917000000000000000000000003030306060608080b0d0a16000000000000000003030303030307070808080c0e0d1400000000000000000404040404040404070707090d0d1500000000000000000004040404040404040406080c0c1500000000000000000303030303030303030307070b0d1400000000000000000000000000000004040408080c0612000001010101010101010101010105050509090c0c130f00000202020200000002020202020202020606090913100003030300000000000000000303030303030306061410030000000000000000000000000303030303030303150f000000000000000000000000040404040404040404090d0000000000000000000404040404040404040404040c0a0000000003030303030303030303030303030303031106)
def st_3_4 : ℕ × ℕ × ℕ × ℕ := (9, 97, 120, 0x13011800000000000000000000000d120219000000000000000000080c0f16041900000000000000000608090f16051a00000000000000030307090d14061b00000000000004040404070910071c00000000000004040404040b16071c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c012a00000000000000000000000017012b00000000000000000000101418032b00000000000000000d1114161c052a00000000000000000c0c0f1117052b000000000000070b0b0c0c0c12072b00000000060808000b0b0f1519092a030307000000080c0e14181a200d280004000000000000090d1315190c2a00000000000000000000040008032e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1012031e000000000000000000000b0d11031f000000000000000000000a0c10031f0000000000000000000707090b041f000000000000000000000404060321000000000000000000000003030223)
def st_3_5 : ℕ × ℕ × ℕ × ℕ := (53, 145, 72, 0x3201440000000000262d0245000000001c232a03460000181a20252c0546001214151b21280647101214181c1f2607471115181a2027320746000000001b222d03470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181e024b0000171b1f252905491a1e20262a2c320746001d1f25292b31064700181a2024262c06480000151b1f2127054900000012161c1e044b000000000f0013034d)
def st_3_6 : ℕ × ℕ × ℕ × ℕ := (0, 0, 16, 0x0)
def st_4_1 : ℕ × ℕ × ℕ × ℕ := (1, 32, 184, 0x1010101010106010000000000000000000000000000020202020202020702000000000000000000000000000000030303030303060300000000000000000000000000000004040404040406040000000000000000000000000000000404040404040605000000000000000000000000000005050505050505070500000000000000000000000000000006060606060606060000000000000000000000000000000606060606070607000000000000000000000000000000070707070707060800000000000000000000000000000707070707080807080000000000000000000000000006060606060608090809000000000000000000000000000707070707070709080a00000000000000000000000000070707070708080a080a000000000000000000000000000606060606080909080b000000000000000000000000000404040407090a0a080b00000000000000000000000000000005080a0a0a0a060a0000000000000000000000000001010106090b0b0b080b0000000000000000000000000000020202070a0b0b070c0000000000000000000000000003030303080a0a0c080c00000000000000000000000000040404040408080b080d00000000000000000000000000040404040404090c080d0000000000000000000000000005050505050a0c0c080c000000000000000000000000000606060606060a0a080d00000000000000000000000000060606060606060b080d000000000000000000000007070707070707070b0b0a0c0000000000000007070707070707070707070a0a0a0e0a0000000000000006060606060606060606060606060e0b000000000007070707070707070707070707070707100b000000000707070707070707070707070707070707110a00000006060606060606060606060606060606060612080400000404040404040404040404040404040404041505)
def st_4_2 : ℕ × ℕ × ℕ × ℕ := (1, 58, 152, 0x601060000000000000000000000000000000607020700000000000000000000000000000707080308000000000000000000000000000707070804090000000000000000000000000606060609050a000000000000000000000707070707090a070a000000000000000000000000070707080b050b000000000000000000000000000606090b040c000000000000000000000000000404090a040d0000000000000000000000000000080b0d030d0000000000000000000000000001060b0c040e0000000000000000000000000002020a0d040f0000000000000000000000000003080d0e040f0000000000000000000000000004040c0e041000000000000000000000000005050a0e0e0510000000000000000000000506060e0f0f0f070f000000000000000000000000070c0f1010051000000000000000000000000000080e1010041100000000000000000000000000080c0f0f041200000000000000000000000000080d0d12041200000000000000000000000000090909110413000000000000000000000000000a0a0a0f0414000000000000000000000000000a0b0b130414000000000000000000000000000b0b0c1104150000000000000000000000000b0c0c0d130515000000000000000000000a0c0c0d111414071400000000000000000000000b0d0d0d1212061500000000000000000000000c0c0d0d0e0e0616000000000000000000000c0c0c0c0e0f140716000000000000000000080b0d0d0d0d0f100817000000000000000000090c0d0d0d0e101408170000000000000000000c0c0c0e0e1013150816000000000000000000000a0d0d0d0f0f110717000000000000000000060b0d0d0e0e101308170000000000000000000b0b0c0e0f0f141408160000000000000000000a0a0f1010141414081400000000000000000000060b0e1010101007150000000000000000000007070c0f11111107160000000000000000000000080d101111120616000000000000000000000000090e1010120517000000000000000000000009090e0e1112061700000000000000000000080a0a0f1111130716000000000000000000000609090b0f0f1207170000000000000000000207070a0a0b0e1108170000000000000000000308080a0a0a0f1208160000000000000000000808080b0b101212081400000000000000000000040409090c10100715000000000000000000050505050a0a0c0e0815000000000000000000060606060a0a0a0f0814000000000000000606060606060b0b0f0f0a1200000007070707070707070b0b0b0e0e0e0e0f00000000070707070707070707070a0a0a0d1000000006060606060606060606060606060e100007070707000000070707070707070707100f0700000000000000000707070707070707110d0000000000000000060606060606060606090a00000000000404040404040404040404040c06)
def st_4_3 : ℕ × ℕ × ℕ × ℕ := (6, 91, 72, 0x1b011c00000000001319021d00000000001315021e0000000000151b021e00000000001519021f0000001314151d041f0f1313151b1d1e071e00000000171b1c031f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c21022b000000181d1f25042a0019001f23262606280000001d1f24240429000000001d1e20032a000017191a1e20052a00000000171a1c032b00000000171818032b00001314141e23052a00121214151a1f062b1313131315161a072c00000000131314032f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016011f00000000001214021f0000000e0e1012041e000a000e0e0e13061c0a0a0a0a0f0f13071a00000006060b0b041c00000000070707031e000000000007070220)
def st_4_4 : ℕ × ℕ × ℕ × ℕ := (44, 137, 72, 0x3701480000000000333a024800000000000036014900000000003234024900000000003a4002480000000000003a01490000000000383c024900000000383b4303483236393b4143440746003233393f4142064700002f353b3d3e054800002c33393b3c05490000000037383c034900000000000038014a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c014700000000003838024800000000003438024800000000000032014900000000002e3002490000000000303202480000000000002e01490000000000282a024900000000252626034800002222273136054600001d1e1e282d054700191a1a24292e06471a1b1b202425290747000000001c20210349)
def st_4_5 : ℕ × ℕ × ℕ × ℕ := (0, 0, 16, 0x0)
def st_5_1 : ℕ × ℕ × ℕ × ℕ := (1, 58, 120, 0x6010600000000000000000000000707020700000000000000000000080808030800000000000000000008080809040900000000000000000009090909040a00000000000000000a0a0a0a0a050a000000000000000000000a0b0b030b000000000000000000000b0b0c030c000000000000000000000b0c0c030d000000000000000000000c0d0d030d000000000000000000000b0d0e030e000000000000000000000c0c0e030f0000000000000000000d0d0d0f040f000000000000000000000e0e0e03100000000000000000000e0f0f0f041000000000000000000f0f0f0f0f050f000000000000000000001010100310000000000000000000001111110311000000000000000000001111110312000000000000000000001212120312000000000000000000001212130313000000000000000000001111130314000000000000000000121212140414000000000000000000001213130315000000000000000000111314140415000000000000000f121414141406140000000000000010101315151506150000000000000010111114151506160000000000000011121214141606160000000000000000000012121503170000000000000000001313131604170000000000000000131414161605160000000000000000000000141402170000000000000000000000151502170000000000000000000015151503160000000000000014141414141406140000000000000015151515151506150000000000000000001515151504160000000000000000001414141604160000000000000000000012121503170000000000000000000f0f1316041700000000000000000a101416160516000000000000000000000014140217000000000000000000000011150217000000000000000000001215150316000000000000000d12121414140614000000000000000d0d0d111111061500000000000000000c0c0c0c1205150000000000000d0d0d0d0d1212071400000d0d0d0d0d0d0d0d1111110b120c0c0c0c0c0c0c0c0c0f0f0f0f0d0f00000a00000a0a0a0a0a0a0a0a0b1000000000000000000b0b0b0b0b051000000000000000000b0b0b0b0b050f0000000000000a0a0a0a0a0a0a070d000008080808080808080808080b0a050505050505050505050505050d06)
def st_5_2 : ℕ × ℕ × ℕ × ℕ := (8, 90, 72, 0x1b011d0000000000191c021e00000016171c1d041e00000000001b1d021f00000018191d1d041f000000001a1d1e032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242828032a001f25252828280628001f0020252525062900000020202020042a00000021212127042a00000000002122022b00000020202227042b00000000001e21022d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016011f00000000111117031e0c0c0c12121717071c000d0d000d0d12061e0000000000000d0121)
def st_5_3 : ℕ × ℕ × ℕ × ℕ := (48, 135, 48, 0x3f014900003a4402493a3f4445044800004142024900003d4502493d41454504480042424603480000003d014a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b01480000343602490031313103492c2c383e04480000333902490000333402492e2f393e0448000034380249)
def st_5_4 : ℕ × ℕ × ℕ × ℕ := (0, 0, 16, 0x0)
def st_6_1 : ℕ × ℕ × ℕ × ℕ := (8, 90, 72, 0x1d011d00000000001b1d021e0000001c1c1c1e041e00000000001d1d021f0000001d1e1e1e041f000000001e1e1e032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292929032a00282828282828062800290029292929062900000029292929042a0000002828282a042a00000000002629022b0000002323272a042b00000000002424022d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b011f00000000151b1b031e151515151a1a1a071c00141400141414061e000000000000120121)
def st_6_2 : ℕ × ℕ × ℕ × ℕ := (48, 135, 48, 0x46014900004446024943454547044800004446024900004545024945464646044800464646034800000047014a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044014800003d3e0249003c3e4403493d3e4345044800003d3f024900003e4302493a3d4144044800003b3e0249)
def st_6_3 : ℕ × ℕ × ℕ × ℕ := (0, 0, 16, 0x0)
def st_7_1 : ℕ × ℕ × ℕ × ℕ := (48, 136, 40, 0x464802480000470149454548034946484803480046460249474747034947474703480046460249000047014b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004701484646480348004447024941454803494648480348004646024943434703494447470348000044014a)
def st_7_2 : ℕ × ℕ × ℕ × ℕ := (0, 0, 16, 0x0)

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

set_option maxHeartbeats 0 in
def vst_1_1_c0 : Holds (everyFrom (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 1 3 = true) := ⟨by decide +kernel⟩
theorem vst_1_1 : verifyStage (stTable 1 1) (fun m b => bell 1 m b (certified stTable 1 0)) = true := by
  refine verifyStage_of_rows st_1_1 (fun m b => bell 1 m b (certified stTable 1 0)) 4 rfl ?_
  have h0 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 1 = true := every_lt_start st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))
  have h1 : every (rowOK st_1_1 (fun m b => bell 1 m b (certified stTable 1 0))) 4 = true := every_append 4 h0 vst_1_1_c0.out rfl
  exact h1

set_option maxHeartbeats 0 in
def vst_1_2_c0 : Holds (everyFrom (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 1 7 = true) := ⟨by decide +kernel⟩
theorem vst_1_2 : verifyStage (stTable 1 2) (fun m b => bell 2 m b (certified stTable 1 1)) = true := by
  refine verifyStage_of_rows st_1_2 (fun m b => bell 2 m b (certified stTable 1 1)) 8 rfl ?_
  have h0 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 1 = true := every_lt_start st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))
  have h1 : every (rowOK st_1_2 (fun m b => bell 2 m b (certified stTable 1 1))) 8 = true := every_append 8 h0 vst_1_2_c0.out rfl
  exact h1

set_option maxHeartbeats 0 in
def vst_1_3_c0 : Holds (everyFrom (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 1 15 = true) := ⟨by decide +kernel⟩
theorem vst_1_3 : verifyStage (stTable 1 3) (fun m b => bell 3 m b (certified stTable 1 2)) = true := by
  refine verifyStage_of_rows st_1_3 (fun m b => bell 3 m b (certified stTable 1 2)) 16 rfl ?_
  have h0 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 1 = true := every_lt_start st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))
  have h1 : every (rowOK st_1_3 (fun m b => bell 3 m b (certified stTable 1 2))) 16 = true := every_append 16 h0 vst_1_3_c0.out rfl
  exact h1

set_option maxHeartbeats 0 in
def vst_1_4_c0 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_4_c1 : Holds (everyFrom (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 17 15 = true) := ⟨by decide +kernel⟩
theorem vst_1_4 : verifyStage (stTable 1 4) (fun m b => bell 4 m b (certified stTable 1 3)) = true := by
  refine verifyStage_of_rows st_1_4 (fun m b => bell 4 m b (certified stTable 1 3)) 32 rfl ?_
  have h0 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 1 = true := every_lt_start st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))
  have h1 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 17 = true := every_append 17 h0 vst_1_4_c0.out rfl
  have h2 : every (rowOK st_1_4 (fun m b => bell 4 m b (certified stTable 1 3))) 32 = true := every_append 32 h1 vst_1_4_c1.out rfl
  exact h2

set_option maxHeartbeats 0 in
def vst_1_5_c0 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_5_c1 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 17 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_5_c2 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 33 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_5_c3 : Holds (everyFrom (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 49 13 = true) := ⟨by decide +kernel⟩
theorem vst_1_5 : verifyStage (stTable 1 5) (fun m b => bell 5 m b (certified stTable 1 4)) = true := by
  refine verifyStage_of_rows st_1_5 (fun m b => bell 5 m b (certified stTable 1 4)) 62 rfl ?_
  have h0 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 1 = true := every_lt_start st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))
  have h1 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 17 = true := every_append 17 h0 vst_1_5_c0.out rfl
  have h2 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 33 = true := every_append 33 h1 vst_1_5_c1.out rfl
  have h3 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 49 = true := every_append 49 h2 vst_1_5_c2.out rfl
  have h4 : every (rowOK st_1_5 (fun m b => bell 5 m b (certified stTable 1 4))) 62 = true := every_append 62 h3 vst_1_5_c3.out rfl
  exact h4

set_option maxHeartbeats 0 in
def vst_1_6_c0 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 13 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_6_c1 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 29 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_6_c2 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 45 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_6_c3 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 61 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_6_c4 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 77 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_6_c5 : Holds (everyFrom (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 93 9 = true) := ⟨by decide +kernel⟩
theorem vst_1_6 : verifyStage (stTable 1 6) (fun m b => bell 6 m b (certified stTable 1 5)) = true := by
  refine verifyStage_of_rows st_1_6 (fun m b => bell 6 m b (certified stTable 1 5)) 102 rfl ?_
  have h0 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 13 = true := every_lt_start st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))
  have h1 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 29 = true := every_append 29 h0 vst_1_6_c0.out rfl
  have h2 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 45 = true := every_append 45 h1 vst_1_6_c1.out rfl
  have h3 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 61 = true := every_append 61 h2 vst_1_6_c2.out rfl
  have h4 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 77 = true := every_append 77 h3 vst_1_6_c3.out rfl
  have h5 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 93 = true := every_append 93 h4 vst_1_6_c4.out rfl
  have h6 : every (rowOK st_1_6 (fun m b => bell 6 m b (certified stTable 1 5))) 102 = true := every_append 102 h5 vst_1_6_c5.out rfl
  exact h6

set_option maxHeartbeats 0 in
def vst_1_7_c0 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 63 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_7_c1 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 79 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_7_c2 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 95 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_7_c3 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 111 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_7_c4 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 127 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_7_c5 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 143 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_1_7_c6 : Holds (everyFrom (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 159 4 = true) := ⟨by decide +kernel⟩
theorem vst_1_7 : verifyStage (stTable 1 7) (fun m b => bellExact 7 m b (certified stTable 1 6)) = true := by
  refine verifyStage_of_rows st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6)) 163 rfl ?_
  have h0 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 63 = true := every_lt_start st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))
  have h1 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 79 = true := every_append 79 h0 vst_1_7_c0.out rfl
  have h2 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 95 = true := every_append 95 h1 vst_1_7_c1.out rfl
  have h3 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 111 = true := every_append 111 h2 vst_1_7_c2.out rfl
  have h4 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 127 = true := every_append 127 h3 vst_1_7_c3.out rfl
  have h5 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 143 = true := every_append 143 h4 vst_1_7_c4.out rfl
  have h6 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 159 = true := every_append 159 h5 vst_1_7_c5.out rfl
  have h7 : every (rowOK st_1_7 (fun m b => bellExact 7 m b (certified stTable 1 6))) 163 = true := every_append 163 h6 vst_1_7_c6.out rfl
  exact h7

theorem vst_1_8 : verifyStage (stTable 1 8) (fun m b => bell 8 m b (certified stTable 1 7)) = true := by
  refine verifyStage_of_rows st_1_8 (fun m b => bell 8 m b (certified stTable 1 7)) 0 rfl ?_
  have h0 : every (rowOK st_1_8 (fun m b => bell 8 m b (certified stTable 1 7))) 0 = true := every_lt_start st_1_8 (fun m b => bell 8 m b (certified stTable 1 7))
  exact h0

set_option maxHeartbeats 0 in
def vst_2_1_c0 : Holds (everyFrom (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 1 7 = true) := ⟨by decide +kernel⟩
theorem vst_2_1 : verifyStage (stTable 2 1) (fun m b => bell 2 m b (certified stTable 2 0)) = true := by
  refine verifyStage_of_rows st_2_1 (fun m b => bell 2 m b (certified stTable 2 0)) 8 rfl ?_
  have h0 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 1 = true := every_lt_start st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))
  have h1 : every (rowOK st_2_1 (fun m b => bell 2 m b (certified stTable 2 0))) 8 = true := every_append 8 h0 vst_2_1_c0.out rfl
  exact h1

set_option maxHeartbeats 0 in
def vst_2_2_c0 : Holds (everyFrom (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 1 15 = true) := ⟨by decide +kernel⟩
theorem vst_2_2 : verifyStage (stTable 2 2) (fun m b => bell 3 m b (certified stTable 2 1)) = true := by
  refine verifyStage_of_rows st_2_2 (fun m b => bell 3 m b (certified stTable 2 1)) 16 rfl ?_
  have h0 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 1 = true := every_lt_start st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))
  have h1 : every (rowOK st_2_2 (fun m b => bell 3 m b (certified stTable 2 1))) 16 = true := every_append 16 h0 vst_2_2_c0.out rfl
  exact h1

set_option maxHeartbeats 0 in
def vst_2_3_c0 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_3_c1 : Holds (everyFrom (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 17 15 = true) := ⟨by decide +kernel⟩
theorem vst_2_3 : verifyStage (stTable 2 3) (fun m b => bell 4 m b (certified stTable 2 2)) = true := by
  refine verifyStage_of_rows st_2_3 (fun m b => bell 4 m b (certified stTable 2 2)) 32 rfl ?_
  have h0 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 1 = true := every_lt_start st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))
  have h1 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 17 = true := every_append 17 h0 vst_2_3_c0.out rfl
  have h2 : every (rowOK st_2_3 (fun m b => bell 4 m b (certified stTable 2 2))) 32 = true := every_append 32 h1 vst_2_3_c1.out rfl
  exact h2

set_option maxHeartbeats 0 in
def vst_2_4_c0 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_4_c1 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 17 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_4_c2 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 33 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_4_c3 : Holds (everyFrom (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 49 9 = true) := ⟨by decide +kernel⟩
theorem vst_2_4 : verifyStage (stTable 2 4) (fun m b => bell 5 m b (certified stTable 2 3)) = true := by
  refine verifyStage_of_rows st_2_4 (fun m b => bell 5 m b (certified stTable 2 3)) 58 rfl ?_
  have h0 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 1 = true := every_lt_start st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))
  have h1 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 17 = true := every_append 17 h0 vst_2_4_c0.out rfl
  have h2 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 33 = true := every_append 33 h1 vst_2_4_c1.out rfl
  have h3 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 49 = true := every_append 49 h2 vst_2_4_c2.out rfl
  have h4 : every (rowOK st_2_4 (fun m b => bell 5 m b (certified stTable 2 3))) 58 = true := every_append 58 h3 vst_2_4_c3.out rfl
  exact h4

set_option maxHeartbeats 0 in
def vst_2_5_c0 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 7 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_5_c1 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 23 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_5_c2 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 39 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_5_c3 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 55 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_5_c4 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 71 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_5_c5 : Holds (everyFrom (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 87 3 = true) := ⟨by decide +kernel⟩
theorem vst_2_5 : verifyStage (stTable 2 5) (fun m b => bell 6 m b (certified stTable 2 4)) = true := by
  refine verifyStage_of_rows st_2_5 (fun m b => bell 6 m b (certified stTable 2 4)) 90 rfl ?_
  have h0 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 7 = true := every_lt_start st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))
  have h1 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 23 = true := every_append 23 h0 vst_2_5_c0.out rfl
  have h2 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 39 = true := every_append 39 h1 vst_2_5_c1.out rfl
  have h3 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 55 = true := every_append 55 h2 vst_2_5_c2.out rfl
  have h4 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 71 = true := every_append 71 h3 vst_2_5_c3.out rfl
  have h5 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 87 = true := every_append 87 h4 vst_2_5_c4.out rfl
  have h6 : every (rowOK st_2_5 (fun m b => bell 6 m b (certified stTable 2 4))) 90 = true := every_append 90 h5 vst_2_5_c5.out rfl
  exact h6

set_option maxHeartbeats 0 in
def vst_2_6_c0 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 46 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_6_c1 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 62 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_6_c2 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 78 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_6_c3 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 94 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_6_c4 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 110 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_2_6_c5 : Holds (everyFrom (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 126 7 = true) := ⟨by decide +kernel⟩
theorem vst_2_6 : verifyStage (stTable 2 6) (fun m b => bellExact 7 m b (certified stTable 2 5)) = true := by
  refine verifyStage_of_rows st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5)) 133 rfl ?_
  have h0 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 46 = true := every_lt_start st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))
  have h1 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 62 = true := every_append 62 h0 vst_2_6_c0.out rfl
  have h2 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 78 = true := every_append 78 h1 vst_2_6_c1.out rfl
  have h3 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 94 = true := every_append 94 h2 vst_2_6_c2.out rfl
  have h4 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 110 = true := every_append 110 h3 vst_2_6_c3.out rfl
  have h5 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 126 = true := every_append 126 h4 vst_2_6_c4.out rfl
  have h6 : every (rowOK st_2_6 (fun m b => bellExact 7 m b (certified stTable 2 5))) 133 = true := every_append 133 h5 vst_2_6_c5.out rfl
  exact h6

theorem vst_2_7 : verifyStage (stTable 2 7) (fun m b => bell 8 m b (certified stTable 2 6)) = true := by
  refine verifyStage_of_rows st_2_7 (fun m b => bell 8 m b (certified stTable 2 6)) 0 rfl ?_
  have h0 : every (rowOK st_2_7 (fun m b => bell 8 m b (certified stTable 2 6))) 0 = true := every_lt_start st_2_7 (fun m b => bell 8 m b (certified stTable 2 6))
  exact h0

set_option maxHeartbeats 0 in
def vst_3_1_c0 : Holds (everyFrom (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 1 15 = true) := ⟨by decide +kernel⟩
theorem vst_3_1 : verifyStage (stTable 3 1) (fun m b => bell 3 m b (certified stTable 3 0)) = true := by
  refine verifyStage_of_rows st_3_1 (fun m b => bell 3 m b (certified stTable 3 0)) 16 rfl ?_
  have h0 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 1 = true := every_lt_start st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))
  have h1 : every (rowOK st_3_1 (fun m b => bell 3 m b (certified stTable 3 0))) 16 = true := every_append 16 h0 vst_3_1_c0.out rfl
  exact h1

set_option maxHeartbeats 0 in
def vst_3_2_c0 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_2_c1 : Holds (everyFrom (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 17 15 = true) := ⟨by decide +kernel⟩
theorem vst_3_2 : verifyStage (stTable 3 2) (fun m b => bell 4 m b (certified stTable 3 1)) = true := by
  refine verifyStage_of_rows st_3_2 (fun m b => bell 4 m b (certified stTable 3 1)) 32 rfl ?_
  have h0 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 1 = true := every_lt_start st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))
  have h1 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 17 = true := every_append 17 h0 vst_3_2_c0.out rfl
  have h2 : every (rowOK st_3_2 (fun m b => bell 4 m b (certified stTable 3 1))) 32 = true := every_append 32 h1 vst_3_2_c1.out rfl
  exact h2

set_option maxHeartbeats 0 in
def vst_3_3_c0 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_3_c1 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 17 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_3_c2 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 33 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_3_c3 : Holds (everyFrom (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 49 13 = true) := ⟨by decide +kernel⟩
theorem vst_3_3 : verifyStage (stTable 3 3) (fun m b => bell 5 m b (certified stTable 3 2)) = true := by
  refine verifyStage_of_rows st_3_3 (fun m b => bell 5 m b (certified stTable 3 2)) 62 rfl ?_
  have h0 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 1 = true := every_lt_start st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))
  have h1 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 17 = true := every_append 17 h0 vst_3_3_c0.out rfl
  have h2 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 33 = true := every_append 33 h1 vst_3_3_c1.out rfl
  have h3 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 49 = true := every_append 49 h2 vst_3_3_c2.out rfl
  have h4 : every (rowOK st_3_3 (fun m b => bell 5 m b (certified stTable 3 2))) 62 = true := every_append 62 h3 vst_3_3_c3.out rfl
  exact h4

set_option maxHeartbeats 0 in
def vst_3_4_c0 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 9 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_4_c1 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 25 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_4_c2 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 41 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_4_c3 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 57 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_4_c4 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 73 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_4_c5 : Holds (everyFrom (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 89 8 = true) := ⟨by decide +kernel⟩
theorem vst_3_4 : verifyStage (stTable 3 4) (fun m b => bell 6 m b (certified stTable 3 3)) = true := by
  refine verifyStage_of_rows st_3_4 (fun m b => bell 6 m b (certified stTable 3 3)) 97 rfl ?_
  have h0 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 9 = true := every_lt_start st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))
  have h1 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 25 = true := every_append 25 h0 vst_3_4_c0.out rfl
  have h2 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 41 = true := every_append 41 h1 vst_3_4_c1.out rfl
  have h3 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 57 = true := every_append 57 h2 vst_3_4_c2.out rfl
  have h4 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 73 = true := every_append 73 h3 vst_3_4_c3.out rfl
  have h5 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 89 = true := every_append 89 h4 vst_3_4_c4.out rfl
  have h6 : every (rowOK st_3_4 (fun m b => bell 6 m b (certified stTable 3 3))) 97 = true := every_append 97 h5 vst_3_4_c5.out rfl
  exact h6

set_option maxHeartbeats 0 in
def vst_3_5_c0 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 53 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_5_c1 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 69 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_5_c2 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 85 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_5_c3 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 101 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_5_c4 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 117 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_3_5_c5 : Holds (everyFrom (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 133 12 = true) := ⟨by decide +kernel⟩
theorem vst_3_5 : verifyStage (stTable 3 5) (fun m b => bellExact 7 m b (certified stTable 3 4)) = true := by
  refine verifyStage_of_rows st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4)) 145 rfl ?_
  have h0 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 53 = true := every_lt_start st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))
  have h1 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 69 = true := every_append 69 h0 vst_3_5_c0.out rfl
  have h2 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 85 = true := every_append 85 h1 vst_3_5_c1.out rfl
  have h3 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 101 = true := every_append 101 h2 vst_3_5_c2.out rfl
  have h4 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 117 = true := every_append 117 h3 vst_3_5_c3.out rfl
  have h5 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 133 = true := every_append 133 h4 vst_3_5_c4.out rfl
  have h6 : every (rowOK st_3_5 (fun m b => bellExact 7 m b (certified stTable 3 4))) 145 = true := every_append 145 h5 vst_3_5_c5.out rfl
  exact h6

theorem vst_3_6 : verifyStage (stTable 3 6) (fun m b => bell 8 m b (certified stTable 3 5)) = true := by
  refine verifyStage_of_rows st_3_6 (fun m b => bell 8 m b (certified stTable 3 5)) 0 rfl ?_
  have h0 : every (rowOK st_3_6 (fun m b => bell 8 m b (certified stTable 3 5))) 0 = true := every_lt_start st_3_6 (fun m b => bell 8 m b (certified stTable 3 5))
  exact h0

set_option maxHeartbeats 0 in
def vst_4_1_c0 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_1_c1 : Holds (everyFrom (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 17 15 = true) := ⟨by decide +kernel⟩
theorem vst_4_1 : verifyStage (stTable 4 1) (fun m b => bell 4 m b (certified stTable 4 0)) = true := by
  refine verifyStage_of_rows st_4_1 (fun m b => bell 4 m b (certified stTable 4 0)) 32 rfl ?_
  have h0 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 1 = true := every_lt_start st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))
  have h1 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 17 = true := every_append 17 h0 vst_4_1_c0.out rfl
  have h2 : every (rowOK st_4_1 (fun m b => bell 4 m b (certified stTable 4 0))) 32 = true := every_append 32 h1 vst_4_1_c1.out rfl
  exact h2

set_option maxHeartbeats 0 in
def vst_4_2_c0 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_2_c1 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 17 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_2_c2 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 33 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_2_c3 : Holds (everyFrom (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 49 9 = true) := ⟨by decide +kernel⟩
theorem vst_4_2 : verifyStage (stTable 4 2) (fun m b => bell 5 m b (certified stTable 4 1)) = true := by
  refine verifyStage_of_rows st_4_2 (fun m b => bell 5 m b (certified stTable 4 1)) 58 rfl ?_
  have h0 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 1 = true := every_lt_start st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))
  have h1 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 17 = true := every_append 17 h0 vst_4_2_c0.out rfl
  have h2 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 33 = true := every_append 33 h1 vst_4_2_c1.out rfl
  have h3 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 49 = true := every_append 49 h2 vst_4_2_c2.out rfl
  have h4 : every (rowOK st_4_2 (fun m b => bell 5 m b (certified stTable 4 1))) 58 = true := every_append 58 h3 vst_4_2_c3.out rfl
  exact h4

set_option maxHeartbeats 0 in
def vst_4_3_c0 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 6 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_3_c1 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 22 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_3_c2 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 38 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_3_c3 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 54 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_3_c4 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 70 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_3_c5 : Holds (everyFrom (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 86 5 = true) := ⟨by decide +kernel⟩
theorem vst_4_3 : verifyStage (stTable 4 3) (fun m b => bell 6 m b (certified stTable 4 2)) = true := by
  refine verifyStage_of_rows st_4_3 (fun m b => bell 6 m b (certified stTable 4 2)) 91 rfl ?_
  have h0 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 6 = true := every_lt_start st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))
  have h1 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 22 = true := every_append 22 h0 vst_4_3_c0.out rfl
  have h2 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 38 = true := every_append 38 h1 vst_4_3_c1.out rfl
  have h3 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 54 = true := every_append 54 h2 vst_4_3_c2.out rfl
  have h4 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 70 = true := every_append 70 h3 vst_4_3_c3.out rfl
  have h5 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 86 = true := every_append 86 h4 vst_4_3_c4.out rfl
  have h6 : every (rowOK st_4_3 (fun m b => bell 6 m b (certified stTable 4 2))) 91 = true := every_append 91 h5 vst_4_3_c5.out rfl
  exact h6

set_option maxHeartbeats 0 in
def vst_4_4_c0 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 44 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_4_c1 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 60 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_4_c2 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 76 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_4_c3 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 92 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_4_c4 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 108 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_4_4_c5 : Holds (everyFrom (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 124 13 = true) := ⟨by decide +kernel⟩
theorem vst_4_4 : verifyStage (stTable 4 4) (fun m b => bellExact 7 m b (certified stTable 4 3)) = true := by
  refine verifyStage_of_rows st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3)) 137 rfl ?_
  have h0 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 44 = true := every_lt_start st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))
  have h1 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 60 = true := every_append 60 h0 vst_4_4_c0.out rfl
  have h2 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 76 = true := every_append 76 h1 vst_4_4_c1.out rfl
  have h3 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 92 = true := every_append 92 h2 vst_4_4_c2.out rfl
  have h4 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 108 = true := every_append 108 h3 vst_4_4_c3.out rfl
  have h5 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 124 = true := every_append 124 h4 vst_4_4_c4.out rfl
  have h6 : every (rowOK st_4_4 (fun m b => bellExact 7 m b (certified stTable 4 3))) 137 = true := every_append 137 h5 vst_4_4_c5.out rfl
  exact h6

theorem vst_4_5 : verifyStage (stTable 4 5) (fun m b => bell 8 m b (certified stTable 4 4)) = true := by
  refine verifyStage_of_rows st_4_5 (fun m b => bell 8 m b (certified stTable 4 4)) 0 rfl ?_
  have h0 : every (rowOK st_4_5 (fun m b => bell 8 m b (certified stTable 4 4))) 0 = true := every_lt_start st_4_5 (fun m b => bell 8 m b (certified stTable 4 4))
  exact h0

set_option maxHeartbeats 0 in
def vst_5_1_c0 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_1_c1 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 17 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_1_c2 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 33 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_1_c3 : Holds (everyFrom (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 49 9 = true) := ⟨by decide +kernel⟩
theorem vst_5_1 : verifyStage (stTable 5 1) (fun m b => bell 5 m b (certified stTable 5 0)) = true := by
  refine verifyStage_of_rows st_5_1 (fun m b => bell 5 m b (certified stTable 5 0)) 58 rfl ?_
  have h0 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 1 = true := every_lt_start st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))
  have h1 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 17 = true := every_append 17 h0 vst_5_1_c0.out rfl
  have h2 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 33 = true := every_append 33 h1 vst_5_1_c1.out rfl
  have h3 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 49 = true := every_append 49 h2 vst_5_1_c2.out rfl
  have h4 : every (rowOK st_5_1 (fun m b => bell 5 m b (certified stTable 5 0))) 58 = true := every_append 58 h3 vst_5_1_c3.out rfl
  exact h4

set_option maxHeartbeats 0 in
def vst_5_2_c0 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 8 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_2_c1 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 24 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_2_c2 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 40 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_2_c3 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 56 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_2_c4 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 72 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_2_c5 : Holds (everyFrom (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 88 2 = true) := ⟨by decide +kernel⟩
theorem vst_5_2 : verifyStage (stTable 5 2) (fun m b => bell 6 m b (certified stTable 5 1)) = true := by
  refine verifyStage_of_rows st_5_2 (fun m b => bell 6 m b (certified stTable 5 1)) 90 rfl ?_
  have h0 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 8 = true := every_lt_start st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))
  have h1 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 24 = true := every_append 24 h0 vst_5_2_c0.out rfl
  have h2 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 40 = true := every_append 40 h1 vst_5_2_c1.out rfl
  have h3 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 56 = true := every_append 56 h2 vst_5_2_c2.out rfl
  have h4 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 72 = true := every_append 72 h3 vst_5_2_c3.out rfl
  have h5 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 88 = true := every_append 88 h4 vst_5_2_c4.out rfl
  have h6 : every (rowOK st_5_2 (fun m b => bell 6 m b (certified stTable 5 1))) 90 = true := every_append 90 h5 vst_5_2_c5.out rfl
  exact h6

set_option maxHeartbeats 0 in
def vst_5_3_c0 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 48 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_3_c1 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 64 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_3_c2 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 80 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_3_c3 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 96 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_3_c4 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 112 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_5_3_c5 : Holds (everyFrom (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 128 7 = true) := ⟨by decide +kernel⟩
theorem vst_5_3 : verifyStage (stTable 5 3) (fun m b => bellExact 7 m b (certified stTable 5 2)) = true := by
  refine verifyStage_of_rows st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2)) 135 rfl ?_
  have h0 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 48 = true := every_lt_start st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))
  have h1 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 64 = true := every_append 64 h0 vst_5_3_c0.out rfl
  have h2 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 80 = true := every_append 80 h1 vst_5_3_c1.out rfl
  have h3 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 96 = true := every_append 96 h2 vst_5_3_c2.out rfl
  have h4 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 112 = true := every_append 112 h3 vst_5_3_c3.out rfl
  have h5 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 128 = true := every_append 128 h4 vst_5_3_c4.out rfl
  have h6 : every (rowOK st_5_3 (fun m b => bellExact 7 m b (certified stTable 5 2))) 135 = true := every_append 135 h5 vst_5_3_c5.out rfl
  exact h6

theorem vst_5_4 : verifyStage (stTable 5 4) (fun m b => bell 8 m b (certified stTable 5 3)) = true := by
  refine verifyStage_of_rows st_5_4 (fun m b => bell 8 m b (certified stTable 5 3)) 0 rfl ?_
  have h0 : every (rowOK st_5_4 (fun m b => bell 8 m b (certified stTable 5 3))) 0 = true := every_lt_start st_5_4 (fun m b => bell 8 m b (certified stTable 5 3))
  exact h0

set_option maxHeartbeats 0 in
def vst_6_1_c0 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 8 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_1_c1 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 24 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_1_c2 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 40 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_1_c3 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 56 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_1_c4 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 72 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_1_c5 : Holds (everyFrom (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 88 2 = true) := ⟨by decide +kernel⟩
theorem vst_6_1 : verifyStage (stTable 6 1) (fun m b => bell 6 m b (certified stTable 6 0)) = true := by
  refine verifyStage_of_rows st_6_1 (fun m b => bell 6 m b (certified stTable 6 0)) 90 rfl ?_
  have h0 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 8 = true := every_lt_start st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))
  have h1 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 24 = true := every_append 24 h0 vst_6_1_c0.out rfl
  have h2 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 40 = true := every_append 40 h1 vst_6_1_c1.out rfl
  have h3 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 56 = true := every_append 56 h2 vst_6_1_c2.out rfl
  have h4 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 72 = true := every_append 72 h3 vst_6_1_c3.out rfl
  have h5 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 88 = true := every_append 88 h4 vst_6_1_c4.out rfl
  have h6 : every (rowOK st_6_1 (fun m b => bell 6 m b (certified stTable 6 0))) 90 = true := every_append 90 h5 vst_6_1_c5.out rfl
  exact h6

set_option maxHeartbeats 0 in
def vst_6_2_c0 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 48 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_2_c1 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 64 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_2_c2 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 80 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_2_c3 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 96 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_2_c4 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 112 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_6_2_c5 : Holds (everyFrom (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 128 7 = true) := ⟨by decide +kernel⟩
theorem vst_6_2 : verifyStage (stTable 6 2) (fun m b => bellExact 7 m b (certified stTable 6 1)) = true := by
  refine verifyStage_of_rows st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1)) 135 rfl ?_
  have h0 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 48 = true := every_lt_start st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))
  have h1 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 64 = true := every_append 64 h0 vst_6_2_c0.out rfl
  have h2 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 80 = true := every_append 80 h1 vst_6_2_c1.out rfl
  have h3 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 96 = true := every_append 96 h2 vst_6_2_c2.out rfl
  have h4 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 112 = true := every_append 112 h3 vst_6_2_c3.out rfl
  have h5 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 128 = true := every_append 128 h4 vst_6_2_c4.out rfl
  have h6 : every (rowOK st_6_2 (fun m b => bellExact 7 m b (certified stTable 6 1))) 135 = true := every_append 135 h5 vst_6_2_c5.out rfl
  exact h6

theorem vst_6_3 : verifyStage (stTable 6 3) (fun m b => bell 8 m b (certified stTable 6 2)) = true := by
  refine verifyStage_of_rows st_6_3 (fun m b => bell 8 m b (certified stTable 6 2)) 0 rfl ?_
  have h0 : every (rowOK st_6_3 (fun m b => bell 8 m b (certified stTable 6 2))) 0 = true := every_lt_start st_6_3 (fun m b => bell 8 m b (certified stTable 6 2))
  exact h0

set_option maxHeartbeats 0 in
def vst_7_1_c0 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 48 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_7_1_c1 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 64 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_7_1_c2 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 80 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_7_1_c3 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 96 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_7_1_c4 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 112 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def vst_7_1_c5 : Holds (everyFrom (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 128 8 = true) := ⟨by decide +kernel⟩
theorem vst_7_1 : verifyStage (stTable 7 1) (fun m b => bellExact 7 m b (certified stTable 7 0)) = true := by
  refine verifyStage_of_rows st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0)) 136 rfl ?_
  have h0 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 48 = true := every_lt_start st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))
  have h1 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 64 = true := every_append 64 h0 vst_7_1_c0.out rfl
  have h2 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 80 = true := every_append 80 h1 vst_7_1_c1.out rfl
  have h3 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 96 = true := every_append 96 h2 vst_7_1_c2.out rfl
  have h4 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 112 = true := every_append 112 h3 vst_7_1_c3.out rfl
  have h5 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 128 = true := every_append 128 h4 vst_7_1_c4.out rfl
  have h6 : every (rowOK st_7_1 (fun m b => bellExact 7 m b (certified stTable 7 0))) 136 = true := every_append 136 h5 vst_7_1_c5.out rfl
  exact h6

theorem vst_7_2 : verifyStage (stTable 7 2) (fun m b => bell 8 m b (certified stTable 7 1)) = true := by
  refine verifyStage_of_rows st_7_2 (fun m b => bell 8 m b (certified stTable 7 1)) 0 rfl ?_
  have h0 : every (rowOK st_7_2 (fun m b => bell 8 m b (certified stTable 7 1))) 0 = true := every_lt_start st_7_2 (fun m b => bell 8 m b (certified stTable 7 1))
  exact h0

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

def cut_146 : ℕ → ℕ
  | 1 => 222
  | 2 => 179
  | 3 => 196
  | 4 => 185
  | 5 => 182
  | 6 => 182
  | 7 => 184
  | _ => 0
def bd_146 : ℕ → ℕ
  | 1 => 10
  | 2 => 39
  | 3 => 64
  | 4 => 92
  | 5 => 118
  | 6 => 131
  | 7 => 140
  | _ => 0
theorem hcut_146 : ∀ r, 1 ≤ r → r ≤ 7 → cut_146 r ≤ 512 := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
set_option maxHeartbeats 0 in
def hbd_146_chk : Holds (every (fun r => decide (bd_146 r ≤ bellGap 13 (cut_146 r) 146 (lookup (stTable r (8 - r))))) 8 = true) := ⟨by decide +kernel⟩
theorem hbd_146 : ∀ r, 1 ≤ r → r ≤ 7 → bd_146 r ≤ bellGap (159 - 146) (cut_146 r) 146 (lookup (stTable r (8 - r))) := by
  intro r _ hr7
  exact of_decide_eq_true (every_spec hbd_146_chk.out (by omega))
def F_146 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 146)
noncomputable def K6_146 := k6V9 (Nat.pow 2 (bd_146 1)) (Nat.pow 2 (bd_146 2)) (Nat.pow 2 (bd_146 3)) (Nat.pow 2 (bd_146 4)) (Nat.pow 2 (bd_146 5)) (Nat.pow 2 (bd_146 6))
set_option maxHeartbeats 0 in
def ch_146_0 : Holds (levelK K6_146 (Nat.pow 2 140) (Nat.pow 2 142) F_146 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ch_146_1 : Holds (levelK K6_146 (Nat.pow 2 142) (Nat.pow 2 144) F_146 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ch_146_2 : Holds (levelK K6_146 (Nat.pow 2 144) (Nat.pow 2 145) F_146 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ch_146_3 : Holds (levelK K6_146 (Nat.pow 2 145) (Nat.pow 2 146) F_146 false = false) := ⟨by decide +kernel⟩
theorem solve_M_146 {A : Finset ℕ} (hA : A ⊆ Icc 1 159) (hNA : 159 ∈ A) (hc : A.card = 9)
    (_ : 146 < 159) (hMA : 146 ∈ A.erase 159) (hMle : ∀ y ∈ A.erase 159, y ≤ 146) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute hA hNA hMA hMle hc (by omega) (by omega) hcut_146 hex8_all hbd_146 fun c =>
    start_range c (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_146_0.out) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_146_1.out) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_146_2.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_146_3.out))))

def cut_147 : ℕ → ℕ
  | 1 => 218
  | 2 => 178
  | 3 => 197
  | 4 => 173
  | 5 => 181
  | 6 => 181
  | 7 => 182
  | _ => 0
def bd_147 : ℕ → ℕ
  | 1 => 8
  | 2 => 36
  | 3 => 59
  | 4 => 89
  | 5 => 113
  | 6 => 129
  | 7 => 136
  | _ => 0
theorem hcut_147 : ∀ r, 1 ≤ r → r ≤ 7 → cut_147 r ≤ 512 := by
  intro r hr1 hr7
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
set_option maxHeartbeats 0 in
def hbd_147_chk : Holds (every (fun r => decide (bd_147 r ≤ bellGap 12 (cut_147 r) 147 (lookup (stTable r (8 - r))))) 8 = true) := ⟨by decide +kernel⟩
theorem hbd_147 : ∀ r, 1 ≤ r → r ≤ 7 → bd_147 r ≤ bellGap (159 - 147) (cut_147 r) 147 (lookup (stTable r (8 - r))) := by
  intro r _ hr7
  exact of_decide_eq_true (every_spec hbd_147_chk.out (by omega))
def F_147 : Nat := fcommon (fcommon F0 (Nat.pow 2 159)) (Nat.pow 2 147)
noncomputable def K6_147 := k6V9 (Nat.pow 2 (bd_147 1)) (Nat.pow 2 (bd_147 2)) (Nat.pow 2 (bd_147 3)) (Nat.pow 2 (bd_147 4)) (Nat.pow 2 (bd_147 5)) (Nat.pow 2 (bd_147 6))
set_option maxHeartbeats 0 in
def ch_147_0 : Holds (levelK K6_147 (Nat.pow 2 136) (Nat.pow 2 139) F_147 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ch_147_1 : Holds (levelK K6_147 (Nat.pow 2 139) (Nat.pow 2 141) F_147 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ch_147_2 : Holds (levelK K6_147 (Nat.pow 2 141) (Nat.pow 2 143) F_147 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ch_147_3 : Holds (levelK K6_147 (Nat.pow 2 143) (Nat.pow 2 144) F_147 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ch_147_4 : Holds (levelK K6_147 (Nat.pow 2 144) (Nat.pow 2 145) F_147 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ch_147_5 : Holds (levelK K6_147 (Nat.pow 2 145) (Nat.pow 2 146) F_147 false = false) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def ch_147_6 : Holds (levelK K6_147 (Nat.pow 2 146) (Nat.pow 2 147) F_147 false = false) := ⟨by decide +kernel⟩
theorem solve_M_147 {A : Finset ℕ} (hA : A ⊆ Icc 1 159) (hNA : 159 ∈ A) (hc : A.card = 9)
    (_ : 147 < 159) (hMA : 147 ∈ A.erase 159) (hMle : ∀ y ∈ A.erase 159, y ≤ 147) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_refute hA hNA hMA hMle hc (by omega) (by omega) hcut_147 hex8_all hbd_147 fun c =>
    start_range c (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_147_0.out) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_147_1.out) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_147_2.out) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_147_3.out) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_147_4.out) (split_range (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_147_5.out) (R_range_all (k6V9_complete c) (k6V9_mono _ _ _ _ _ _) ch_147_6.out)))))))

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro A hA hNA hlo hhi hc _ _ _
  exact by_max2 (lo := 146) (hi := 147) hA hNA hc (Or.inr hlo) hhi
    (split_range (single_M (solve_M_146 hA hNA hc))
      (single_M (solve_M_147 hA hNA hc)))
