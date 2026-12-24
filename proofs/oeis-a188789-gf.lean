import OMAStatements.S_oeis_a188789_gf
import Mathlib

namespace A1887P

/-- Unit move number `a` (coordinate `a % 4`, sign `+` for `a < 4`) evaluated at coordinate `i`. -/
def dv (a : ℕ) (i : Fin 4) : ℤ := if a % 4 = i.val then (if a < 4 then 1 else -1) else 0

/-- Integer code of a point (injective on points with small coordinates). -/
def code (p : Fin 4 → ℤ) : ℤ := p 0 + 16 * p 1 + 256 * p 2 + 4096 * p 3

/-- State of the walk enumeration. `path` is a ghost field (never evaluated by the kernel). -/
structure St where
  cur : Fin 4 → ℤ
  vis : List ℤ
  lo : Fin 4 → ℤ
  hi : Fin 4 → ℤ
  alive : Bool
  path : List (Fin 4 → ℤ)

def step (s : St) (a : ℕ) : St where
  cur := fun i => s.cur i + dv a i
  vis := code (fun i => s.cur i + dv a i) :: s.vis
  lo := fun i => min (s.lo i) (s.cur i + dv a i)
  hi := fun i => max (s.hi i) (s.cur i + dv a i)
  alive := s.alive && !(s.vis.contains (code (fun i => s.cur i + dv a i)))
  path := s.path ++ [fun i => s.cur i + dv a i]

def init : St := ⟨fun _ => 0, [0], fun _ => 0, fun _ => 0, true, [fun _ => 0]⟩

def dfs (wt : St → ℕ) : ℕ → St → ℕ
  | 0, s => wt s
  | m + 1, s => if s.alive then ((List.range 8).map (fun a => dfs wt m (step s a))).sum else 0

def ext (s : St) (i : Fin 4) : ℕ := (s.hi i - s.lo i).toNat

def wtA (n : ℕ) (s : St) : ℕ :=
  if s.alive then (n - ext s 0) * (n - ext s 1) * (n - ext s 2) * (n - ext s 3) else 0

def wt0 (s : St) : ℕ := if s.alive then 1 else 0

def wt1 (s : St) : ℕ := if s.alive then ext s 0 + ext s 1 + ext s 2 + ext s 3 else 0

def wt2 (s : St) : ℕ := if s.alive then
  ext s 0 * ext s 1 + ext s 0 * ext s 2 + ext s 0 * ext s 3 + ext s 1 * ext s 2
    + ext s 1 * ext s 3 + ext s 2 * ext s 3 else 0

def wt3 (s : St) : ℕ := if s.alive then
  ext s 0 * ext s 1 * ext s 2 + ext s 0 * ext s 1 * ext s 3 + ext s 0 * ext s 2 * ext s 3
    + ext s 1 * ext s 2 * ext s 3 else 0

def wt4 (s : St) : ℕ := if s.alive then ext s 0 * ext s 1 * ext s 2 * ext s 3 else 0

/-- All nine weights packed in base `10^8`. -/
def wP (s : St) : ℕ :=
  wt0 s + 100000000 * (wt1 s + 100000000 * (wt2 s + 100000000 * (wt3 s + 100000000 * (wt4 s
    + 100000000 * (wtA 1 s + 100000000 * (wtA 2 s + 100000000 * (wtA 3 s
    + 100000000 * wtA 4 s)))))))


/-- Position after the first `k` moves of the move list `l`. -/
def P (l : List ℕ) (k : ℕ) (i : Fin 4) : ℤ := ((l.take k).map (fun a => dv a i)).sum

lemma dv_abs (a : ℕ) (i : Fin 4) : -1 ≤ dv a i ∧ dv a i ≤ 1 := by
  unfold dv; split_ifs <;> omega

lemma P_abs (l : List ℕ) (k : ℕ) (i : Fin 4) : -(k : ℤ) ≤ P l k i ∧ P l k i ≤ k := by
  induction l generalizing k with
  | nil => simp [P]
  | cons a l ih =>
    cases k with
    | zero => simp [P]
    | succ k =>
      have h1 := ih k
      have h2 := dv_abs a i
      simp only [P, List.take_succ_cons, List.map_cons, List.sum_cons] at h1 ⊢
      push_cast
      constructor <;> omega

lemma P_append_le (l : List ℕ) (a k : ℕ) (hk : k ≤ l.length) : P (l ++ [a]) k = P l k := by
  funext i
  simp only [P, List.take_append_of_le_length hk]

lemma P_append_len (l : List ℕ) (a : ℕ) :
    P (l ++ [a]) (l.length + 1) = fun i => P l l.length i + dv a i := by
  funext i
  have : (l ++ [a]).take (l.length + 1) = l ++ [a] := by
    apply List.take_of_length_le; simp
  simp only [P, this, List.take_length, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero]

lemma code_inj (p q : Fin 4 → ℤ) (hp : ∀ i, -7 ≤ p i ∧ p i ≤ 7) (hq : ∀ i, -7 ≤ q i ∧ q i ≤ 7)
    (h : code p = code q) : p = q := by
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2; have p3 := hp 3
  have q0 := hq 0; have q1 := hq 1; have q2 := hq 2; have q3 := hq 3
  unfold code at h
  funext i
  fin_cases i <;> simp <;> omega

/-- Invariant of the enumeration state after the moves `l`. -/
def Inv (l : List ℕ) (s : St) : Prop :=
  s.cur = P l l.length ∧
  s.path = (List.range (l.length + 1)).map (P l) ∧
  (∀ z, z ∈ s.vis ↔ ∃ p ∈ s.path, code p = z) ∧
  (s.alive = true ↔ s.path.Nodup) ∧
  (∀ i, (∀ p ∈ s.path, s.lo i ≤ p i ∧ p i ≤ s.hi i) ∧ (∃ p ∈ s.path, p i = s.lo i) ∧
    (∃ p ∈ s.path, p i = s.hi i)) ∧
  (∀ i, s.hi i - s.lo i ≤ l.length)

lemma inv_init : Inv [] init := by
  have h0 : P [] 0 = fun _ => 0 := by funext i; simp [P]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [init, h0]
  · simp [init, h0]
  · intro z; simp [init, code, eq_comm]
  · simp [init]
  · intro i; simp [init]
  · intro i; simp [init]

lemma inv_step (l : List ℕ) (a : ℕ) (s : St) (hl : l.length ≤ 6) (h : Inv l s) :
    Inv (l ++ [a]) (step s a) := by
  obtain ⟨hcur, hpath, hvis, halive, hlh, hext⟩ := h
  have hlen : (l ++ [a]).length = l.length + 1 := by simp
  have hcP : (fun i => s.cur i + dv a i) = P (l ++ [a]) (l ++ [a]).length := by
    rw [hlen, P_append_len, ← hcur]
  have hpath' : s.path ++ [fun i => s.cur i + dv a i]
      = (List.range ((l ++ [a]).length + 1)).map (P (l ++ [a])) := by
    rw [hcP, hlen, List.range_succ, List.map_append, hpath]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    exact (P_append_le l a k (by omega)).symm
  have hbd : ∀ p ∈ s.path, ∀ i, -7 ≤ p i ∧ p i ≤ 7 := by
    intro p hp i
    rw [hpath, List.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    rw [List.mem_range] at hk
    have := P_abs l k i
    have hk' : (k : ℤ) ≤ 7 := by exact_mod_cast (by omega : k ≤ 7)
    constructor <;> omega
  have hcur_mem : s.cur ∈ s.path := by
    rw [hpath, hcur]; exact List.mem_map.2 ⟨l.length, by simp, rfl⟩
  have hcb : ∀ i, -7 ≤ s.cur i + dv a i ∧ s.cur i + dv a i ≤ 7 := by
    intro i
    have h1 := P_abs (l ++ [a]) (l ++ [a]).length i
    have e := congrFun hcP i
    rw [← e, hlen] at h1
    have hk' : ((l.length + 1 : ℕ) : ℤ) ≤ 7 := by exact_mod_cast (by omega : l.length + 1 ≤ 7)
    constructor <;> omega
  refine ⟨hcP, hpath', ?_, ?_, ?_, ?_⟩
  · intro z
    show z ∈ code (fun i => s.cur i + dv a i) :: s.vis ↔
      ∃ p ∈ s.path ++ [fun i => s.cur i + dv a i], code p = z
    rw [List.mem_cons, hvis]
    constructor
    · rintro (h | ⟨p, hp, hpz⟩)
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h.symm⟩
      · exact ⟨p, List.mem_append_left _ hp, hpz⟩
    · rintro ⟨p, hp, hpz⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact Or.inr ⟨p, hp, hpz⟩
      · rw [List.mem_singleton] at hp
        subst hp
        exact Or.inl hpz.symm
  · show (s.alive && !(s.vis.contains (code (fun i => s.cur i + dv a i)))) = true ↔
      (s.path ++ [fun i => s.cur i + dv a i]).Nodup
    rw [← List.concat_eq_append, List.nodup_concat, Bool.and_eq_true, halive]
    have key : s.vis.contains (code (fun i => s.cur i + dv a i)) = true ↔
        (fun i => s.cur i + dv a i) ∈ s.path := by
      rw [List.contains_iff_mem, hvis]
      constructor
      · rintro ⟨p, hp, hpc⟩
        rw [code_inj p _ (hbd p hp) hcb hpc] at hp
        exact hp
      · intro hc
        exact ⟨_, hc, rfl⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true, key]
    tauto
  · intro i
    obtain ⟨hb, ⟨p1, hp1, hp1e⟩, ⟨p2, hp2, hp2e⟩⟩ := hlh i
    have hci := hb _ hcur_mem
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      show min (s.lo i) (s.cur i + dv a i) ≤ p i ∧ p i ≤ max (s.hi i) (s.cur i + dv a i)
      change p ∈ s.path ++ [fun i => s.cur i + dv a i] at hp
      rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · have := hb p hp; constructor <;> omega
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · show ∃ p ∈ s.path ++ [fun i => s.cur i + dv a i], p i = min (s.lo i) (s.cur i + dv a i)
      by_cases hc : s.lo i ≤ s.cur i + dv a i
      · exact ⟨p1, List.mem_append_left _ hp1, by rw [min_eq_left hc]; exact hp1e⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
          rw [min_eq_right (by omega)]⟩
    · show ∃ p ∈ s.path ++ [fun i => s.cur i + dv a i], p i = max (s.hi i) (s.cur i + dv a i)
      by_cases hc : s.cur i + dv a i ≤ s.hi i
      · exact ⟨p2, List.mem_append_left _ hp2, by rw [max_eq_left hc]; exact hp2e⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
          rw [max_eq_right (by omega)]⟩
  · intro i
    show max (s.hi i) (s.cur i + dv a i) - min (s.lo i) (s.cur i + dv a i) ≤ ((l ++ [a]).length : ℤ)
    have h1 := hext i
    have h2 := (hlh i).1 _ hcur_mem
    have h3 := dv_abs a i
    rw [hlen]; push_cast
    omega

lemma inv_foldl (l : List ℕ) (hl : l.length ≤ 7) : Inv l (l.foldl step init) := by
  induction l using List.reverseRecOn with
  | nil => exact inv_init
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hl' : l.length ≤ 6 := by simp at hl; omega
    exact inv_step l a _ hl' (ih (by omega))


open OMA.S_oeis_a188789_gf

/-- The move list of a step function. -/
def lst (σ : Fin 5 → Fin 8) : List ℕ := List.ofFn (fun j => (σ j : ℕ))

/-- Position after `k` moves of `σ`. -/
def Q (σ : Fin 5 → Fin 8) (k : Fin 6) (i : Fin 4) : ℤ := P (lst σ) k.val i

lemma lst_length (σ : Fin 5 → Fin 8) : (lst σ).length = 5 := by simp [lst]

lemma Q_zero (σ : Fin 5 → Fin 8) (i : Fin 4) : Q σ 0 i = 0 := by simp [Q, P]

lemma P_succ (l : List ℕ) (k : ℕ) (hk : k < l.length) (i : Fin 4) :
    P l (k + 1) i = P l k i + dv l[k] i := by
  simp only [P, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

lemma Q_succ (σ : Fin 5 → Fin 8) (k : Fin 5) (i : Fin 4) :
    Q σ k.succ i = Q σ k.castSucc i + dv (σ k) i := by
  simp only [Q, Fin.val_succ, Fin.val_castSucc]
  rw [P_succ _ _ (by rw [lst_length]; exact k.isLt)]
  simp only [lst, List.getElem_ofFn]

/-- The move number of a unit vector. -/
def dirOf (v : Fin 4 → ℤ) : Fin 8 :=
  if v 0 = 1 then 0 else if v 1 = 1 then 1 else if v 2 = 1 then 2 else if v 3 = 1 then 3 else
  if v 0 = -1 then 4 else if v 1 = -1 then 5 else if v 2 = -1 then 6 else 7

lemma dv_dirOf (v : Fin 4 → ℤ) (h : ∑ i, (v i).natAbs = 1) (i : Fin 4) :
    dv (dirOf v) i = v i := by
  rw [Fin.sum_univ_four] at h
  unfold dirOf
  fin_cases i <;> split_ifs <;> simp [dv] <;> omega

lemma dirOf_dv (a : Fin 8) : dirOf (fun i => dv a i) = a := by
  fin_cases a <;> simp [dirOf, dv]

lemma natAbs_dv (a : Fin 8) : ∑ i, (dv a i).natAbs = 1 := by
  fin_cases a <;> simp [Fin.sum_univ_four, dv]

/-- The moves of a walk. -/
def stepsOf {n : ℕ} (w : Fin 6 → Fin 4 → Fin n) : Fin 5 → Fin 8 :=
  fun k => dirOf (fun i => (w k.succ i : ℤ) - (w k.castSucc i : ℤ))

lemma walk_pos {n : ℕ} (w : Fin 6 → Fin 4 → Fin n) (hw : w ∈ Walks n) :
    ∀ k : Fin 6, ∀ i, (w k i : ℤ) = w 0 i + Q (stepsOf w) k i := by
  have hstep : ∀ k : Fin 5, ∀ i, (w k.succ i : ℤ) = w k.castSucc i + dv (stepsOf w k) i := by
    intro k i
    have hadj := hw.2 k
    have hs : ∑ j, ((fun j => (w k.succ j : ℤ) - (w k.castSucc j : ℤ)) j).natAbs = 1 := by
      unfold Adj at hadj
      rw [← hadj]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Int.natAbs_neg]
      congr 1
      ring
    have := dv_dirOf _ hs i
    simp only [stepsOf]
    rw [this]
    ring
  intro k
  induction k using Fin.induction with
  | zero => intro i; simp [Q_zero]
  | succ k ih => intro i; rw [hstep k i, ih i, Q_succ]; ring

/-- Starting points for which the walk of moves `σ` stays in the grid. -/
def Fits (n : ℕ) (σ : Fin 5 → Fin 8) (q : Fin 4 → Fin n) : Prop :=
  ∀ k : Fin 6, ∀ i, 0 ≤ (q i : ℤ) + Q σ k i ∧ (q i : ℤ) + Q σ k i < n

/-- The walk with start `q` and moves `σ`. -/
def mkW {n : ℕ} (σ : Fin 5 → Fin 8) (q : Fin 4 → Fin n) (hq : Fits n σ q) :
    Fin 6 → Fin 4 → Fin n :=
  fun k i => ⟨((q i : ℤ) + Q σ k i).toNat, by have := hq k i; omega⟩

lemma mkW_val {n : ℕ} (σ : Fin 5 → Fin 8) (q : Fin 4 → Fin n) (hq : Fits n σ q) (k : Fin 6)
    (i : Fin 4) : (mkW σ q hq k i : ℤ) = q i + Q σ k i := by
  have := hq k i
  simp only [mkW]
  omega

lemma mkW_mem {n : ℕ} (σ : Fin 5 → Fin 8) (hinj : Function.Injective (Q σ))
    (q : Fin 4 → Fin n) (hq : Fits n σ q) : mkW σ q hq ∈ Walks n ∧ stepsOf (mkW σ q hq) = σ := by
  have hd : ∀ k : Fin 5, ∀ i, (mkW σ q hq k.succ i : ℤ) - (mkW σ q hq k.castSucc i : ℤ)
      = dv (σ k) i := by
    intro k i
    rw [mkW_val, mkW_val, Q_succ]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k k' h
    apply hinj
    funext i
    have h1 := mkW_val σ q hq k i
    have h2 := mkW_val σ q hq k' i
    rw [h] at h1
    omega
  · intro k
    unfold Adj
    rw [← natAbs_dv (σ k)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.natAbs_neg, ← hd k i]
    congr 1
    ring
  · funext k
    simp only [stepsOf]
    have : (fun i => (mkW σ q hq k.succ i : ℤ) - (mkW σ q hq k.castSucc i : ℤ))
        = fun i => dv (σ k) i := by
      funext i; exact hd k i
    rw [this, dirOf_dv]

lemma fiber_card (n : ℕ) (σ : Fin 5 → Fin 8) :
    Nat.card {w : Walks n // stepsOf w.1 = σ} =
      if Function.Injective (Q σ) then Nat.card {q // Fits n σ q} else 0 := by
  split_ifs with hinj
  · apply Nat.card_congr
    exact {
      toFun := fun w => ⟨w.1.1 0, by
        intro k i
        have h1 := walk_pos w.1.1 w.1.2 k i
        rw [w.2] at h1
        rw [← h1]
        exact ⟨by positivity, by exact_mod_cast (w.1.1 k i).isLt⟩⟩
      invFun := fun q => ⟨⟨mkW σ q.1 q.2, (mkW_mem σ hinj q.1 q.2).1⟩,
        (mkW_mem σ hinj q.1 q.2).2⟩
      left_inv := by
        intro w
        apply Subtype.ext; apply Subtype.ext
        funext k i
        apply Fin.ext
        have h1 := walk_pos w.1.1 w.1.2 k i
        rw [w.2] at h1
        have h2 := mkW_val σ (w.1.1 0) (by
          intro k i
          have h1 := walk_pos w.1.1 w.1.2 k i
          rw [w.2] at h1
          rw [← h1]
          exact ⟨by positivity, by exact_mod_cast (w.1.1 k i).isLt⟩) k i
        simp only at h2 ⊢
        omega
      right_inv := by
        intro q
        apply Subtype.ext
        funext i
        apply Fin.ext
        have h2 := mkW_val σ q.1 q.2 0 i
        rw [Q_zero] at h2
        simp only at h2 ⊢
        omega }
  · rw [Nat.card_eq_zero]
    left
    constructor
    intro w
    apply hinj
    intro k k' h
    apply w.1.2.1
    funext i
    apply Fin.ext
    have h1 := walk_pos w.1.1 w.1.2 k i
    have h2 := walk_pos w.1.1 w.1.2 k' i
    rw [w.2] at h1 h2
    have h3 := congrFun h i
    omega


lemma alive_foldl_false (l : List ℕ) (s : St) (h : s.alive = false) :
    (l.foldl step s).alive = false := by
  induction l generalizing s with
  | nil => exact h
  | cons b l ih =>
    apply ih
    show (s.alive && _) = false
    rw [h]
    rfl

lemma dfs_sum (wt : St → ℕ) (hwt : ∀ s, s.alive = false → wt s = 0) (m : ℕ) (s : St) :
    ∑ σ : Fin m → Fin 8, wt ((List.ofFn (fun j => (σ j : ℕ))).foldl step s) = dfs wt m s := by
  induction m generalizing s with
  | zero => simp [dfs]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ => Fin 8)).sum_comp, Fintype.sum_prod_type]
    by_cases hs : s.alive = true
    · have e : ∀ (b : Fin 8) (τ : Fin m → Fin 8),
          (List.ofFn (fun j => ((Fin.consEquiv (fun _ => Fin 8) (b, τ)) j : ℕ))).foldl step s
            = (List.ofFn (fun j => (τ j : ℕ))).foldl step (step s b) := by
        intro b τ
        simp [Fin.consEquiv, List.ofFn_succ]
      simp_rw [e, ih]
      rw [dfs, if_pos hs]
      simp [List.range_succ, Fin.sum_univ_eight]
      ring
    · have hs' : s.alive = false := by simpa using hs
      rw [dfs, if_neg hs]
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro τ _
      exact hwt _ (alive_foldl_false _ s hs')

lemma dfs_split (wt : St → ℕ) : dfs wt 5 init =
    dfs wt 4 (step init 0) + dfs wt 4 (step init 1) + dfs wt 4 (step init 2)
      + dfs wt 4 (step init 3) + dfs wt 4 (step init 4) + dfs wt 4 (step init 5)
      + dfs wt 4 (step init 6) + dfs wt 4 (step init 7) := by
  have hi : init.alive = true := rfl
  rw [dfs.eq_2, if_pos hi]
  simp [List.range_succ]
  ring

lemma one_dim (n : ℕ) (f : Fin 6 → ℤ) (lo hi : ℤ) (hb : ∀ k, lo ≤ f k ∧ f k ≤ hi)
    (hlo : ∃ k, f k = lo) (hhi : ∃ k, f k = hi) (h0 : f 0 = 0) :
    Nat.card {x : Fin n // ∀ k, 0 ≤ (x : ℤ) + f k ∧ (x : ℤ) + f k < n} = n - (hi - lo).toNat := by
  obtain ⟨k1, hk1⟩ := hlo
  obtain ⟨k2, hk2⟩ := hhi
  have hb0 := hb 0
  rw [h0] at hb0
  have e : ∀ x : Fin n, (∀ k, 0 ≤ (x : ℤ) + f k ∧ (x : ℤ) + f k < n) ↔
      x.val ∈ Finset.Ico (-lo).toNat (n - hi.toNat) := by
    intro x
    rw [Finset.mem_Ico]
    have hx := x.isLt
    constructor
    · intro h
      have a1 := h k1
      have a2 := h k2
      rw [hk1] at a1
      rw [hk2] at a2
      omega
    · intro h k
      have := hb k
      omega
  rw [Nat.card_congr (Equiv.subtypeEquivRight e)]
  have e2 : Nat.card {x : Fin n // x.val ∈ Finset.Ico (-lo).toNat (n - hi.toNat)}
      = (Finset.Ico (-lo).toNat (n - hi.toNat)).card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact {
      toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun y => ⟨⟨y.1, by have := Finset.mem_Ico.1 y.2; omega⟩, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [e2, Nat.card_Ico]
  omega

lemma Q_mem_path (σ : Fin 5 → Fin 8) (k : Fin 6) :
    Q σ k ∈ ((lst σ).foldl step init).path := by
  obtain ⟨_, hpath, -⟩ := inv_foldl (lst σ) (by rw [lst_length]; omega)
  rw [hpath, lst_length]
  exact List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, rfl⟩

lemma mem_path_Q (σ : Fin 5 → Fin 8) (p : Fin 4 → ℤ) (hp : p ∈ ((lst σ).foldl step init).path) :
    ∃ k : Fin 6, Q σ k = p := by
  obtain ⟨_, hpath, -⟩ := inv_foldl (lst σ) (by rw [lst_length]; omega)
  rw [hpath, lst_length, List.mem_map] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  exact ⟨⟨k, List.mem_range.1 hk⟩, rfl⟩

lemma alive_iff (σ : Fin 5 → Fin 8) :
    ((lst σ).foldl step init).alive = true ↔ Function.Injective (Q σ) := by
  obtain ⟨_, hpath, -, halive, -⟩ := inv_foldl (lst σ) (by rw [lst_length]; omega)
  rw [halive, hpath, lst_length, List.nodup_map_iff_inj_on List.nodup_range]
  constructor
  · intro h k k' hkk
    exact Fin.ext (h k.val (List.mem_range.2 k.isLt) k'.val (List.mem_range.2 k'.isLt) hkk)
  · intro h x hx y hy hxy
    have := @h ⟨x, List.mem_range.1 hx⟩ ⟨y, List.mem_range.1 hy⟩ hxy
    exact congrArg Fin.val this

lemma ext_le (σ : Fin 5 → Fin 8) (i : Fin 4) : ext ((lst σ).foldl step init) i ≤ 5 := by
  obtain ⟨-, -, -, -, -, hext⟩ := inv_foldl (lst σ) (by rw [lst_length]; omega)
  have := hext i
  rw [lst_length] at this
  unfold ext
  push_cast at this
  omega

lemma fiber_eq (n : ℕ) (σ : Fin 5 → Fin 8) :
    (if Function.Injective (Q σ) then Nat.card {q // Fits n σ q} else 0)
      = wtA n ((lst σ).foldl step init) := by
  set S := (lst σ).foldl step init with hS
  obtain ⟨-, -, -, -, hlh, -⟩ := inv_foldl (lst σ) (by rw [lst_length]; omega)
  rw [← hS] at hlh
  unfold wtA
  by_cases hinj : Function.Injective (Q σ)
  · have hal : S.alive = true := (alive_iff σ).2 hinj
    rw [if_pos hinj, if_pos hal]
    have e1 : ∀ q : Fin 4 → Fin n, Fits n σ q ↔
        ∀ i, ∀ k : Fin 6, 0 ≤ (q i : ℤ) + Q σ k i ∧ (q i : ℤ) + Q σ k i < n := by
      intro q
      unfold Fits
      exact ⟨fun h i k => h k i, fun h k i => h i k⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight e1),
      Nat.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Fin 4 => Fin n)
        (p := fun i (x : Fin n) => ∀ k : Fin 6, 0 ≤ (x : ℤ) + Q σ k i ∧ (x : ℤ) + Q σ k i < n)),
      Nat.card_pi, Fin.prod_univ_four]
    have hone : ∀ i : Fin 4, Nat.card {x : Fin n // ∀ k : Fin 6,
        0 ≤ (x : ℤ) + Q σ k i ∧ (x : ℤ) + Q σ k i < n} = n - ext S i := by
      intro i
      obtain ⟨hb, ⟨p1, hp1, hp1e⟩, ⟨p2, hp2, hp2e⟩⟩ := hlh i
      apply one_dim n (fun k => Q σ k i) (S.lo i) (S.hi i)
      · intro k
        exact hb _ (Q_mem_path σ k)
      · obtain ⟨k, hk⟩ := mem_path_Q σ p1 hp1
        exact ⟨k, by rw [hk, hp1e]⟩
      · obtain ⟨k, hk⟩ := mem_path_Q σ p2 hp2
        exact ⟨k, by rw [hk, hp2e]⟩
      · exact Q_zero σ i
    rw [hone 0, hone 1, hone 2, hone 3]
  · have hal : ¬ S.alive = true := fun h => hinj ((alive_iff σ).1 h)
    rw [if_neg hinj, if_neg hal]

lemma card_walks (n : ℕ) :
    Nat.card (Walks n) = ∑ σ : Fin 5 → Fin 8, wtA n ((lst σ).foldl step init) := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun w : Walks n => stepsOf w.1)), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro σ _
  rw [fiber_card, fiber_eq]

lemma wtA_dead (n : ℕ) (s : St) (h : s.alive = false) : wtA n s = 0 := by simp [wtA, h]

theorem a_eq_dfs (n : ℕ) : a n = dfs (wtA n) 5 init := by
  rw [a, card_walks, ← dfs_sum _ (wtA_dead n)]
  rfl

lemma wtA_expand (n : ℕ) (s : St) (hs : ∀ i, ext s i ≤ n) :
    (wtA n s : ℤ) = (n : ℤ) ^ 4 * wt0 s - (n : ℤ) ^ 3 * wt1 s + (n : ℤ) ^ 2 * wt2 s
      - (n : ℤ) * wt3 s + wt4 s := by
  unfold wtA wt0 wt1 wt2 wt3 wt4
  split_ifs
  · push_cast [Nat.cast_sub (hs 0), Nat.cast_sub (hs 1), Nat.cast_sub (hs 2), Nat.cast_sub (hs 3)]
    ring
  · simp

theorem kP_0 : dfs wP 4 (step init 0) = 1426560002184000000528000000000000124800008040000149520001031900002323 := by decide +kernel
theorem kP_1 : dfs wP 4 (step init 1) = 1426560002184000000528000000000000124800008040000149520001031900002323 := by decide +kernel
theorem kP_2 : dfs wP 4 (step init 2) = 1426560002184000000528000000000000124800008040000149520001031900002323 := by decide +kernel
theorem kP_3 : dfs wP 4 (step init 3) = 1426560002184000000528000000000000124800008040000149520001031900002323 := by decide +kernel
theorem kP_4 : dfs wP 4 (step init 4) = 1426560002184000000528000000000000124800008040000149520001031900002323 := by decide +kernel
theorem kP_5 : dfs wP 4 (step init 5) = 1426560002184000000528000000000000124800008040000149520001031900002323 := by decide +kernel
theorem kP_6 : dfs wP 4 (step init 6) = 1426560002184000000528000000000000124800008040000149520001031900002323 := by decide +kernel
theorem kP_7 : dfs wP 4 (step init 7) = 1426560002184000000528000000000000124800008040000149520001031900002323 := by decide +kernel


/-- Backward difference with the convention `g (-1) = 0`. -/
def dlt (g : ℕ → ℤ) (k : ℕ) : ℤ := g k - if k = 0 then 0 else g (k - 1)

lemma mk_mul_one_sub_X (g : ℕ → ℤ) :
    PowerSeries.mk g * (1 - PowerSeries.X) = PowerSeries.mk (dlt g) := by
  ext k
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  cases k with
  | zero => simp [dlt]
  | succ k => simp [dlt, PowerSeries.coeff_succ_mul_X]

lemma dlt_succ (g : ℕ → ℤ) (k : ℕ) : dlt g (k + 1) = g (k + 1) - g k := by
  simp [dlt]

lemma dlt5 (g : ℕ → ℤ) (m : ℕ) : dlt (dlt (dlt (dlt (dlt g)))) (m + 5) =
    g (m + 5) - 5 * g (m + 4) + 10 * g (m + 3) - 10 * g (m + 2) + 5 * g (m + 1) - g m := by
  simp only [dlt_succ]
  ring

lemma rhs_eq : (16 * PowerSeries.X ^ 2 * (264 + 9600 * PowerSeries.X + 19368 * PowerSeries.X ^ 2
        - 1656 * PowerSeries.X ^ 3 - 228 * PowerSeries.X ^ 4 + 697 * PowerSeries.X ^ 5
        - 137 * PowerSeries.X ^ 6 - 32 * PowerSeries.X ^ 7) : PowerSeries ℤ) =
    PowerSeries.mk (fun k => if k = 2 then 4224 else if k = 3 then 153600 else
      if k = 4 then 309888 else if k = 5 then -26496 else if k = 6 then -3648 else
      if k = 7 then 11152 else if k = 8 then -2192 else if k = 9 then -512 else 0) := by
  have e : (16 * PowerSeries.X ^ 2 * (264 + 9600 * PowerSeries.X + 19368 * PowerSeries.X ^ 2
        - 1656 * PowerSeries.X ^ 3 - 228 * PowerSeries.X ^ 4 + 697 * PowerSeries.X ^ 5
        - 137 * PowerSeries.X ^ 6 - 32 * PowerSeries.X ^ 7) : PowerSeries ℤ) =
      PowerSeries.C (4224 : ℤ) * PowerSeries.X ^ 2 + PowerSeries.C (153600 : ℤ) * PowerSeries.X ^ 3
      + PowerSeries.C (309888 : ℤ) * PowerSeries.X ^ 4 + PowerSeries.C (-26496 : ℤ) * PowerSeries.X ^ 5
      + PowerSeries.C (-3648 : ℤ) * PowerSeries.X ^ 6 + PowerSeries.C (11152 : ℤ) * PowerSeries.X ^ 7
      + PowerSeries.C (-2192 : ℤ) * PowerSeries.X ^ 8
      + PowerSeries.C (-512 : ℤ) * PowerSeries.X ^ 9 := by
    simp only [map_neg, map_ofNat]
    ring
  rw [e]
  ext k
  simp only [map_add, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mk]
  by_cases hk : k < 10
  · interval_cases k <;> simp
  · simp only [show ¬ (k = 2) by omega, show ¬ (k = 3) by omega, show ¬ (k = 4) by omega,
      show ¬ (k = 5) by omega, show ¬ (k = 6) by omega, show ¬ (k = 7) by omega,
      show ¬ (k = 8) by omega, show ¬ (k = 9) by omega, if_false]
    norm_num

theorem gf_of (f : ℕ → ℤ) (h0 : f 0 = 0) (h1 : f 1 = 0) (h2 : f 2 = 4224) (h3 : f 3 = 174720)
    (h4 : f 4 = 1141248)
    (hp : ∀ n, 5 ≤ n → f n = 18584 * n ^ 4 - 82552 * n ^ 3 + 119616 * n ^ 2 - 64320 * n + 9984) :
    PowerSeries.mk f * (1 - PowerSeries.X) ^ 5 =
      16 * PowerSeries.X ^ 2 * (264 + 9600 * PowerSeries.X + 19368 * PowerSeries.X ^ 2
        - 1656 * PowerSeries.X ^ 3 - 228 * PowerSeries.X ^ 4 + 697 * PowerSeries.X ^ 5
        - 137 * PowerSeries.X ^ 6 - 32 * PowerSeries.X ^ 7) := by
  rw [rhs_eq]
  have e : PowerSeries.mk f * (1 - PowerSeries.X) ^ 5 =
      PowerSeries.mk (dlt (dlt (dlt (dlt (dlt f))))) := by
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, mk_mul_one_sub_X, mk_mul_one_sub_X, mk_mul_one_sub_X, mk_mul_one_sub_X,
      mk_mul_one_sub_X]
  rw [e]
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have h5 := hp 5 le_rfl
  have h6 := hp 6 (by norm_num)
  have h7 := hp 7 (by norm_num)
  have h8 := hp 8 (by norm_num)
  have h9 := hp 9 (by norm_num)
  norm_num at h5 h6 h7 h8 h9
  by_cases hk : k < 10
  · interval_cases k <;> simp [dlt, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    rw [dlt5, hp (m + 5) (by omega), hp (m + 4) (by omega), hp (m + 3) (by omega),
      hp (m + 2) (by omega), hp (m + 1) (by omega), hp m (by omega)]
    simp only [show ¬ (m + 5 = 2) by omega, show ¬ (m + 5 = 3) by omega, show ¬ (m + 5 = 4) by omega,
      show ¬ (m + 5 = 5) by omega, show ¬ (m + 5 = 6) by omega, show ¬ (m + 5 = 7) by omega,
      show ¬ (m + 5 = 8) by omega, show ¬ (m + 5 = 9) by omega, if_false]
    push_cast
    ring


lemma wt0_dead (s : St) (h : s.alive = false) : wt0 s = 0 := by simp [wt0, h]
lemma wt1_dead (s : St) (h : s.alive = false) : wt1 s = 0 := by simp [wt1, h]
lemma wt2_dead (s : St) (h : s.alive = false) : wt2 s = 0 := by simp [wt2, h]
lemma wt3_dead (s : St) (h : s.alive = false) : wt3 s = 0 := by simp [wt3, h]
lemma wt4_dead (s : St) (h : s.alive = false) : wt4 s = 0 := by simp [wt4, h]
lemma wP_dead (s : St) (h : s.alive = false) : wP s = 0 := by
  simp [wP, wt0_dead s h, wt1_dead s h, wt2_dead s h, wt3_dead s h, wt4_dead s h,
    wtA_dead _ s h]

lemma dfs_add (w1 w2 : St → ℕ) (m : ℕ) (s : St) :
    dfs (fun t => w1 t + w2 t) m s = dfs w1 m s + dfs w2 m s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [dfs, dfs, dfs]
    split_ifs
    · simp only [ih, List.sum_map_add]
    · rfl

lemma dfs_mul (c : ℕ) (w : St → ℕ) (m : ℕ) (s : St) :
    dfs (fun t => c * w t) m s = c * dfs w m s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [dfs, dfs]
    split_ifs
    · simp only [ih, List.sum_map_mul_left]
    · rfl

lemma dfs_wP : dfs wP 5 init = dfs wt0 5 init + 100000000 * (dfs wt1 5 init
    + 100000000 * (dfs wt2 5 init + 100000000 * (dfs wt3 5 init + 100000000 * (dfs wt4 5 init
    + 100000000 * (dfs (wtA 1) 5 init + 100000000 * (dfs (wtA 2) 5 init
    + 100000000 * (dfs (wtA 3) 5 init + 100000000 * dfs (wtA 4) 5 init))))))) := by
  show dfs (fun t => wt0 t + 100000000 * (wt1 t + 100000000 * (wt2 t + 100000000 * (wt3 t
    + 100000000 * (wt4 t + 100000000 * (wtA 1 t + 100000000 * (wtA 2 t + 100000000 * (wtA 3 t
    + 100000000 * wtA 4 t)))))))) 5 init = _
  rw [dfs_add, dfs_mul, dfs_add, dfs_mul, dfs_add, dfs_mul, dfs_add, dfs_mul, dfs_add, dfs_mul,
    dfs_add, dfs_mul, dfs_add, dfs_mul, dfs_add, dfs_mul]

lemma dfs_le (wt : St → ℕ) (hwt : ∀ s, s.alive = false → wt s = 0) (K : ℕ)
    (hK : ∀ σ : Fin 5 → Fin 8, wt ((lst σ).foldl step init) ≤ K) : dfs wt 5 init ≤ 32768 * K := by
  rw [← dfs_sum wt hwt]
  calc ∑ σ : Fin 5 → Fin 8, wt ((List.ofFn (fun j => (σ j : ℕ))).foldl step init)
      ≤ ∑ _σ : Fin 5 → Fin 8, K := Finset.sum_le_sum (fun σ _ => hK σ)
    _ = 32768 * K := by simp

lemma m2 {x y : ℕ} (hx : x ≤ 5) (hy : y ≤ 5) : x * y ≤ 25 :=
  (Nat.mul_le_mul hx hy).trans (by norm_num)

lemma m3 {x y z : ℕ} (hx : x ≤ 5) (hy : y ≤ 5) (hz : z ≤ 5) : x * y * z ≤ 125 :=
  (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz).trans (by norm_num)

lemma m4 {x y z t : ℕ} (hx : x ≤ 5) (hy : y ≤ 5) (hz : z ≤ 5) (ht : t ≤ 5) :
    x * y * z * t ≤ 625 :=
  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz) ht).trans (by norm_num)

lemma wt_bounds (σ : Fin 5 → Fin 8) :
    wt0 ((lst σ).foldl step init) ≤ 625 ∧ wt1 ((lst σ).foldl step init) ≤ 625 ∧
    wt2 ((lst σ).foldl step init) ≤ 625 ∧ wt3 ((lst σ).foldl step init) ≤ 625 ∧
    wt4 ((lst σ).foldl step init) ≤ 625 ∧
    ∀ n, n ≤ 4 → wtA n ((lst σ).foldl step init) ≤ 625 := by
  set S := (lst σ).foldl step init with hS
  have e0 : ext S 0 ≤ 5 := ext_le σ 0
  have e1 : ext S 1 ≤ 5 := ext_le σ 1
  have e2 : ext S 2 ≤ 5 := ext_le σ 2
  have e3 : ext S 3 ≤ 5 := ext_le σ 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wt0; split_ifs <;> omega
  · unfold wt1; split_ifs <;> omega
  · unfold wt2
    split_ifs
    · have := m2 e0 e1; have := m2 e0 e2; have := m2 e0 e3; have := m2 e1 e2
      have := m2 e1 e3; have := m2 e2 e3
      omega
    · omega
  · unfold wt3
    split_ifs
    · have := m3 e0 e1 e2; have := m3 e0 e1 e3; have := m3 e0 e2 e3; have := m3 e1 e2 e3
      omega
    · omega
  · unfold wt4
    split_ifs
    · exact m4 e0 e1 e2 e3
    · omega
  · intro n hn
    unfold wtA
    split_ifs
    · exact m4 (by omega) (by omega) (by omega) (by omega)
    · omega

theorem dvals : dfs wt0 5 init = 18584 ∧ dfs wt1 5 init = 82552 ∧ dfs wt2 5 init = 119616 ∧
    dfs wt3 5 init = 64320 ∧ dfs wt4 5 init = 9984 ∧ dfs (wtA 1) 5 init = 0 ∧
    dfs (wtA 2) 5 init = 4224 ∧ dfs (wtA 3) 5 init = 174720 ∧ dfs (wtA 4) 5 init = 1141248 := by
  have hT : dfs wP 5 init = 11412480017472000004224000000000000998400064320001196160008255200018584 := by
    rw [dfs_split, kP_0, kP_1, kP_2, kP_3, kP_4, kP_5, kP_6, kP_7]
  rw [dfs_wP] at hT
  have b0 := dfs_le wt0 wt0_dead 625 (fun σ => (wt_bounds σ).1)
  have b1 := dfs_le wt1 wt1_dead 625 (fun σ => (wt_bounds σ).2.1)
  have b2 := dfs_le wt2 wt2_dead 625 (fun σ => (wt_bounds σ).2.2.1)
  have b3 := dfs_le wt3 wt3_dead 625 (fun σ => (wt_bounds σ).2.2.2.1)
  have b4 := dfs_le wt4 wt4_dead 625 (fun σ => (wt_bounds σ).2.2.2.2.1)
  have bA1 := dfs_le (wtA 1) (wtA_dead 1) 625 (fun σ => (wt_bounds σ).2.2.2.2.2 1 (by norm_num))
  have bA2 := dfs_le (wtA 2) (wtA_dead 2) 625 (fun σ => (wt_bounds σ).2.2.2.2.2 2 (by norm_num))
  have bA3 := dfs_le (wtA 3) (wtA_dead 3) 625 (fun σ => (wt_bounds σ).2.2.2.2.2 3 (by norm_num))
  have bA4 := dfs_le (wtA 4) (wtA_dead 4) 625 (fun σ => (wt_bounds σ).2.2.2.2.2 4 (by norm_num))
  generalize dfs wt0 5 init = x0 at *
  generalize dfs wt1 5 init = x1 at *
  generalize dfs wt2 5 init = x2 at *
  generalize dfs wt3 5 init = x3 at *
  generalize dfs wt4 5 init = x4 at *
  generalize dfs (wtA 1) 5 init = y1 at *
  generalize dfs (wtA 2) 5 init = y2 at *
  generalize dfs (wtA 3) 5 init = y3 at *
  generalize dfs (wtA 4) 5 init = y4 at *
  omega

lemma sumZ (wt : St → ℕ) (hwt : ∀ s, s.alive = false → wt s = 0) :
    ∑ σ : Fin 5 → Fin 8, ((wt ((lst σ).foldl step init) : ℕ) : ℤ) = ((dfs wt 5 init : ℕ) : ℤ) := by
  rw [← dfs_sum wt hwt]
  push_cast
  rfl

theorem a_poly (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) =
    18584 * (n : ℤ) ^ 4 - 82552 * (n : ℤ) ^ 3 + 119616 * (n : ℤ) ^ 2 - 64320 * (n : ℤ) + 9984 := by
  rw [a, card_walks]
  push_cast
  rw [Finset.sum_congr rfl (fun σ _ => wtA_expand n _ (fun i => le_trans (ext_le σ i) hn))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sumZ wt0 wt0_dead, sumZ wt1 wt1_dead, sumZ wt2 wt2_dead, sumZ wt3 wt3_dead,
    sumZ wt4 wt4_dead]
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := dvals
  rw [h0, h1, h2, h3, h4]
  push_cast
  ring

theorem a_small : a 1 = 0 ∧ a 2 = 4224 ∧ a 3 = 174720 ∧ a 4 = 1141248 := by
  obtain ⟨-, -, -, -, -, h1, h2, h3, h4⟩ := dvals
  rw [a_eq_dfs, a_eq_dfs, a_eq_dfs, a_eq_dfs]
  exact ⟨h1, h2, h3, h4⟩

end A1887P

theorem OMA.solution : type_of% @OMA.S_oeis_a188789_gf.main := by
  obtain ⟨h1, h2, h3, h4⟩ := A1887P.a_small
  refine ⟨?_, ?_⟩
  · apply A1887P.gf_of
    · simp
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h4]
    · intro n hn
      rw [if_neg (by omega)]
      exact A1887P.a_poly n hn
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    simp only [show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega,
      show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega,
      show m + 10 - 5 = m + 5 by omega]
    rw [A1887P.a_poly (m + 10) (by omega), A1887P.a_poly (m + 9) (by omega),
      A1887P.a_poly (m + 8) (by omega), A1887P.a_poly (m + 7) (by omega),
      A1887P.a_poly (m + 6) (by omega), A1887P.a_poly (m + 5) (by omega)]
    push_cast
    ring
