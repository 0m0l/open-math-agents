import OMAStatements.S_arxiv_2206_02940

/- The grid construction is inspired by the two paths and successive layers
   of arXiv:2208.13489.  Even rows run in opposite directions alternately.
   Odd rows and odd layers only allow passage at a prescribed endpoint. -/
open Finset OMA.S_arxiv_2206_02940
namespace LongProcess

def near (x y : ℕ) := x+1=y ∨ y+1=x
def flat (x : ℕ) := x % 2 = 0
def turn (m j : ℕ) := if j % 4 = 1 then m else 0
def ok (m j i : ℕ) := flat j ∨ i = turn m j
def up (x y j : ℕ) := near x y ∧ flat j
def down (m x y i : ℕ) := near x y ∧ ok m x i ∧ ok m y i

lemma near.sym {x y : ℕ} (h : near x y) : near y x := h.symm
lemma near.ne {x y : ℕ} (h : near x y) : x ≠ y := by unfold near at h; omega
lemma near.par {x y : ℕ} (h : near x y) (hx : flat x) (hy : flat y) : False := by
  unfold near at h
  unfold flat at *
  omega
lemma near.tri {x y z : ℕ} (h : near x y) (h' : near x z) (h'' : near y z) : False := by
  unfold near at *
  omega

lemma ok.uniq {m i i' j : ℕ} (h : ok m j i) (h' : ok m j i') (hi : i ≠ i') : flat j :=
  h.elim id fun h1 => h'.elim id fun h2 => (hi (h1.trans h2.symm)).elim

lemma down.uniq {m x y i i' : ℕ} (h : down m x y i) (h' : down m x y i') (hii : i ≠ i') :
    False := h.1.par (h.2.1.uniq h'.2.1 hii) (h.2.2.uniq h'.2.2 hii)

/-- An even row follows the inner path either forwards or backwards. An odd row
    is the transition at the common endpoint, with no increase in the clock. -/
def sweep (m j i : ℕ) : ℕ :=
  j / 2 * m + (if j % 4 = 0 then i else if j % 4 = 2 then m-i else m)

lemma sweep_lip {m j i i' : ℕ} (h : i ≤ i'+1) (h' : i' ≤ i+1) :
    sweep m j i ≤ sweep m j i' + 1 := by
  unfold sweep
  split_ifs <;> omega

lemma sweep_same {m j k i : ℕ} (h : down m j k i) : sweep m j i = sweep m k i := by
  have aux (a : ℕ) (ha : ok m a i) (hb : ok m (a+1) i) :
      sweep m a i = sweep m (a+1) i := by
    unfold ok flat turn at ha hb
    unfold sweep
    rcases (show a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 by omega) with h0|h0|h0|h0
    · rw [show (a+1)/2 = a/2 by omega]
      split_ifs at * <;> omega
    · rw [show (a+1)/2 = a/2+1 by omega, Nat.add_mul, one_mul]
      split_ifs at * <;> omega
    · rw [show (a+1)/2 = a/2 by omega]
      split_ifs at * <;> omega
    · rw [show (a+1)/2 = a/2+1 by omega, Nat.add_mul, one_mul]
      split_ifs at * <;> omega
  obtain ⟨h1,h2,h3⟩ := h
  rcases h1 with rfl|rfl
  · exact aux _ h2 h3
  · exact (aux _ h3 h2).symm

def spanN (n : ℕ) := (2*n+1)*n
def time (n a b c : ℕ) := sweep (spanN n) c (sweep n b a)
def live (n t a b c : ℕ) := ok n b a ∧ ok n c a ∧ ok (4*n) c b ∧ time n a b c ≤ t

lemma sweep_last (n : ℕ) : sweep n (4*n) n = spanN n := by
  unfold sweep spanN
  rw [if_pos (by omega), show 4*n/2=2*n by omega]
  ring

lemma moveA {n t a a' b c : ℕ} (h : live n t a b c) (u : up a a' b) (v : up a a' c) :
    live n (t+1) a' b c := by
  refine ⟨.inl u.2, .inl v.2, h.2.2.1, le_trans (sweep_lip (sweep_lip ?_ ?_) (sweep_lip ?_ ?_))
    (Nat.succ_le_succ h.2.2.2)⟩
  all_goals have := u.1; unfold near at this; omega

lemma moveB {n t a b b' c : ℕ} (h : live n t a b c) (u : down n b b' a) (v : up b b' c) :
    live n (t+1) a b' c := by
  refine ⟨u.2.2, h.2.1, .inl v.2, ?_⟩
  unfold time
  rw [← sweep_same u]
  exact Nat.le_succ_of_le h.2.2.2

lemma moveC {n t a b c c' : ℕ} (h : live n t a b c) (u : down n c c' a) (v : down (4*n) c c' b) :
    live n (t+1) a b c' := by
  have hl (j : ℕ) (ha : ok n j a) (hb : ok (4*n) j b) : ok (spanN n) j (sweep n b a) := by
    by_cases hj : flat j
    · exact .inl hj
    right
    rw [ha.resolve_left hj, hb.resolve_left hj]
    unfold turn
    split
    · exact sweep_last n
    · simp [sweep]
  refine ⟨h.1, u.2.2, v.2.2, ?_⟩
  unfold time
  rw [← sweep_same (show down (spanN n) c c' (sweep n b a) from
    ⟨u.1, hl c u.2.1 v.2.1, hl c' u.2.2 v.2.2⟩)]
  exact Nat.le_succ_of_le h.2.2.2

inductive V
  | a (i : ℕ)
  | b (i : ℕ)
  | c (i : ℕ)

open V

/-- A repeated axis describes a permanent edge. Three different axes describe
    a moving front whose time coordinate cannot grow by more than one per round. -/
def rel (n t : ℕ) : V → V → V → Prop
  | a i, a j, b k | a i, b k, a j | b k, a i, a j => up i j k
  | a i, a j, c k | a i, c k, a j | c k, a i, a j => up i j k
  | b i, b j, c k | b i, c k, b j | c k, b i, b j => up i j k
  | b i, b j, a k | b i, a k, b j | a k, b i, b j => down n i j k
  | c i, c j, a k | c i, a k, c j | a k, c i, c j => down n i j k
  | c i, c j, b k | c i, b k, c j | b k, c i, c j => down (4*n) i j k
  | a i, b j, c k | a i, c k, b j | b j, a i, c k
  | b j, c k, a i | c k, a i, b j | c k, b j, a i => live n t i j k
  | _, _, _ => False

variable {n t : ℕ} {x y z w : V}

lemma up.rev {i j k : ℕ} (h : up i j k) : up j i k := ⟨h.1.sym,h.2⟩
lemma down.rev {i j k m : ℕ} (h : down m i j k) : down m j i k := ⟨h.1.sym,h.2.2,h.2.1⟩

lemma rel.swap (h : rel n t x y z) : rel n t y x z := by
  cases x <;> cases y <;> cases z <;> simp only [rel] at * <;>
    first | exact h | exact up.rev h | exact down.rev h

lemma rel.flip (h : rel n t x y z) : rel n t x z y := by
  cases x <;> cases y <;> cases z <;> simp only [rel] at * <;>
    first | exact h | exact up.rev h | exact down.rev h

lemma rel.later (h : rel n t x y z) : rel n (t+1) x y z := by
  cases x <;> cases y <;> cases z <;> simp only [rel] at * <;>
    first | exact h | exact ⟨h.1,h.2.1,h.2.2.1,Nat.le_succ_of_le h.2.2.2⟩

def Safe (n t : ℕ) (x y z w : V) :=
  rel n t x y w → rel n t x z w → rel n t y z w → rel n (t+1) x y z

lemma Safe.swap (h : Safe n t x y z w) : Safe n t y x z w :=
  fun u v r => (h u.swap r v).swap

lemma Safe.flip (h : Safe n t x y z w) : Safe n t x z y w :=
  fun u v r => (h v u r.swap).flip

lemma safe_aaa (i j k : ℕ) (w : V) : Safe n t (a i) (a j) (a k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact (near.tri u.1 v.1 r.1).elim
  · exact (near.tri u.1 v.1 r.1).elim

lemma safe_aab (i j k : ℕ) (w : V) : Safe n t (a i) (a j) (b k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact (down.uniq v r u.1.ne).elim
  · exact ⟨u.1, ok.uniq v.1 r.1 u.1.ne⟩

lemma safe_aac (i j k : ℕ) (w : V) : Safe n t (a i) (a j) (c k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact ⟨u.1, ok.uniq v.2.1 r.2.1 u.1.ne⟩
  · exact (down.uniq v r u.1.ne).elim

lemma safe_abb (i j k : ℕ) (w : V) : Safe n t (a i) (b j) (b k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact (near.par r.1 u.2 v.2).elim
  · exact ⟨r.1, u.1, v.1⟩

lemma safe_abc (i j k : ℕ) (w : V) : Safe n t (a i) (b j) (c k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact moveA r u.rev v.rev
  · exact moveB v u.rev r.rev
  · exact moveC u v.rev r.rev

lemma safe_acc (i j k : ℕ) (w : V) : Safe n t (a i) (c j) (c k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact (near.par r.1 u.2 v.2).elim
  · exact ⟨r.1, u.2.1, v.2.1⟩

lemma safe_bbb (i j k : ℕ) (w : V) : Safe n t (b i) (b j) (b k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact (near.tri u.1 v.1 r.1).elim
  · exact (near.tri u.1 v.1 r.1).elim

lemma safe_bbc (i j k : ℕ) (w : V) : Safe n t (b i) (b j) (c k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact ⟨u.1, ok.uniq v.2.2.1 r.2.2.1 u.1.ne⟩
  · exact (down.uniq v r u.1.ne).elim

lemma safe_bcc (i j k : ℕ) (w : V) : Safe n t (b i) (c j) (c k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact ⟨r.1, u.2.2.1, v.2.2.1⟩
  · exact (near.par r.1 u.2 v.2).elim

lemma safe_ccc (i j k : ℕ) (w : V) : Safe n t (c i) (c j) (c k) w := by
  cases w <;> intro u v r <;> simp only [rel] at u v r ⊢
  · exact (near.tri u.1 v.1 r.1).elim
  · exact (near.tri u.1 v.1 r.1).elim

lemma close_rel (x y z w : V) : Safe n t x y z w := by
  cases x <;> cases y <;> cases z
  · exact (safe_aaa (n := n) (t := t) _ _ _ w)
  · exact (safe_aab (n := n) (t := t) _ _ _ w)
  · exact (safe_aac (n := n) (t := t) _ _ _ w)
  · exact (safe_aab (n := n) (t := t) _ _ _ w).flip
  · exact (safe_abb (n := n) (t := t) _ _ _ w)
  · exact (safe_abc (n := n) (t := t) _ _ _ w)
  · exact (safe_aac (n := n) (t := t) _ _ _ w).flip
  · exact (safe_abc (n := n) (t := t) _ _ _ w).flip
  · exact (safe_acc (n := n) (t := t) _ _ _ w)
  · exact (safe_aab (n := n) (t := t) _ _ _ w).flip.swap
  · exact (safe_abb (n := n) (t := t) _ _ _ w).swap
  · exact (safe_abc (n := n) (t := t) _ _ _ w).swap
  · exact (safe_abb (n := n) (t := t) _ _ _ w).swap.flip
  · exact (safe_bbb (n := n) (t := t) _ _ _ w)
  · exact (safe_bbc (n := n) (t := t) _ _ _ w)
  · exact (safe_abc (n := n) (t := t) _ _ _ w).swap.flip
  · exact (safe_bbc (n := n) (t := t) _ _ _ w).flip
  · exact (safe_bcc (n := n) (t := t) _ _ _ w)
  · exact (safe_aac (n := n) (t := t) _ _ _ w).flip.swap
  · exact (safe_abc (n := n) (t := t) _ _ _ w).flip.swap
  · exact (safe_acc (n := n) (t := t) _ _ _ w).swap
  · exact (safe_abc (n := n) (t := t) _ _ _ w).swap.flip.swap
  · exact (safe_bbc (n := n) (t := t) _ _ _ w).flip.swap
  · exact (safe_bcc (n := n) (t := t) _ _ _ w).swap
  · exact (safe_acc (n := n) (t := t) _ _ _ w).swap.flip
  · exact (safe_bcc (n := n) (t := t) _ _ _ w).swap.flip
  · exact (safe_ccc (n := n) (t := t) _ _ _ w)

lemma rel.diff (h : rel n t x y z) : x ≠ y := by
  rintro rfl
  cases x <;> cases z <;> simp only [rel] at h
  all_goals exact h.1.ne rfl

variable {s : ℕ}

abbrev Family (s : ℕ) := Finset (Finset (Fin s))

noncomputable def seed (n : ℕ) (lab : Fin s → V) : Family s := by
  classical
  exact univ.filter (fun e => e.card = 3 ∧
    ∀ i j k, e = {i,j,k} → rel n 0 (lab i) (lab j) (lab k))

lemma seed_uniform {lab : Fin s → V} (e : Finset (Fin s)) (he : e ∈ seed n lab) : e.card = 3 := by
  classical
  unfold seed at he
  exact (mem_filter.mp he).2.1

lemma triple {i j k : Fin s} (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) :
    ({i,j,k} : Finset _).card = 3 := card_eq_three.mpr ⟨i,j,k,h,h',h'',rfl⟩

lemma seed_mem {lab : Fin s → V} {i j k : Fin s} (h : rel n 0 (lab i) (lab j) (lab k)) :
    {i,j,k} ∈ seed n lab := by
  classical
  have hij := ne_of_apply_ne lab h.diff
  have hik := ne_of_apply_ne lab h.flip.diff
  have hjk := ne_of_apply_ne lab h.swap.flip.diff
  have hc := triple hij hik hjk
  unfold seed
  refine mem_filter.mpr ⟨mem_univ _, hc, ?_⟩
  intro p q r he
  have h1 : ∀ a : Fin s, a = i ∨ a = j ∨ a = k ↔ a = p ∨ a = q ∨ a = r := by
    intro a
    simpa using (show a ∈ ({i,j,k} : Finset _) ↔ a ∈ ({p,q,r} : Finset _) by rw [he])
  have hip := h1 i
  have hjp := h1 j
  have hkp := h1 k
  have h2 := h.flip
  have h3 := h.swap
  have h4 := h.flip.swap
  have h5 := h.swap.flip
  have h6 := h.flip.swap.flip
  grind only

lemma step_extensive (H : Family s) : H ⊆ step H := by
  classical
  unfold step
  exact subset_union_left

lemma iter_extensive (H : Family s) (t : ℕ) : H ⊆ step^[t] H := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (step_extensive _)

lemma runtime_fixed (H : Family s) : step (step^[runTime H] H) = step^[runTime H] H := by
  have h : {t : ℕ | step^[t+1] H = step^[t] H}.Nonempty := by
    by_contra hn
    have aux (t : ℕ) : t ≤ (step^[t] H).card := by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have ne : step (step^[t] H) ≠ step^[t] H := fun h => hn ⟨t, by
          change step^[t+1] H = step^[t] H; rwa [Function.iterate_succ_apply']⟩
        have ss : step^[t] H ⊂ step (step^[t] H) :=
          ⟨step_extensive _, fun u => ne (Subset.antisymm u (step_extensive _))⟩
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (card_lt_card ss))
    exact (Nat.not_succ_le_self _) ((aux (Fintype.card (Finset (Fin s))+1)).trans (card_le_univ _))
  have eq : step^[runTime H+1] H = step^[runTime H] H := Nat.sInf_mem h
  rwa [Function.iterate_succ_apply'] at eq

lemma clock_bound (lab : Fin s → V) (n t : ℕ) {i j k : Fin s}
    (he : {i,j,k} ∈ step^[t] (seed n lab)) : rel n t (lab i) (lab j) (lab k) := by
  classical
  induction t generalizing i j k with
  | zero =>
    change _ ∈ seed n lab at he
    unfold seed at he
    exact (mem_filter.mp he).2.2 i j k rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', step, mem_union] at he
    rcases he with old|new
    · exact (ih old).later
    obtain ⟨_, hc, S, hS, hs, rest⟩ := mem_filter.mp new
    obtain ⟨w,hw,hw'⟩ := exists_mem_notMem_of_card_lt_card (hc.trans_lt (by omega : 3 < S.card))
    have hd : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      refine ⟨?_,?_,?_⟩
      · rintro rfl
        simp at hc
        have := @Finset.card_le_two _ _ i k
        omega
      · rintro rfl
        simp at hc
        have := @Finset.card_le_two _ _ j i
        omega
      · rintro rfl
        simp at hc
        have := @Finset.card_le_two _ _ i j
        omega
    have get (u v : Fin s) (hu : u ∈ ({i,j,k} : Finset _)) (hv : v ∈ ({i,j,k} : Finset _))
        (huv : u ≠ v) : rel n t (lab u) (lab v) (lab w) := by
      apply ih
      apply rest
      · rw [mem_powerset]
        exact insert_subset (hs hu) (insert_subset (hs hv) (singleton_subset_iff.mpr hw))
      · exact triple huv (fun h => hw' (h ▸ hu)) (fun h => hw' (h ▸ hv))
      · intro h
        apply hw'
        rw [← h]
        simp
    exact close_rel _ _ _ _ (get i j (by simp) (by simp) hd.1)
      (get i k (by simp) (by simp) hd.2.1) (get j k (by simp) (by simp) hd.2.2)

lemma fill {H : Family s} (fix : step H = H) {i j k w : Fin s}
    (hij : i ≠ j) (hik : i ≠ k) (hiw : i ≠ w) (hjk : j ≠ k) (hjw : j ≠ w) (hkw : k ≠ w)
    (h1 : {i,j,w} ∈ H) (h2 : {i,k,w} ∈ H) (h3 : {j,k,w} ∈ H) : {i,j,k} ∈ H := by
  classical
  rw [← fix, step, mem_union]
  refine Or.inr (mem_filter.mpr ⟨mem_univ _, triple hij hik hjk, {i,j,k,w},
    card_eq_four.mpr ⟨i,j,k,w,hij,hik,hiw,hjk,hjw,hkw,rfl⟩, by simp, ?_⟩)
  intro f hf hcard hne
  rw [mem_powerset] at hf
  have size : ∀ u v r : Fin s, f ⊆ {u,v,r} → f = {u,v,r} :=
    fun _ _ _ sub => eq_of_subset_of_card_le sub (by rw [hcard]; exact card_le_three)
  by_cases hi : i ∈ f
  · by_cases hj : j ∈ f
    · by_cases hk : k ∈ f
      · exact (hne (eq_of_subset_of_card_le (show ({i,j,k} : Finset _) ⊆ f by
          exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))) (by rw [hcard,triple hij hik hjk])).symm).elim
      · rw [size i j w (by
          intro v hv
          have e := hf hv
          simp only [mem_insert, mem_singleton] at e ⊢
          grind only)]
        exact h1
    · rw [size i k w (by
        intro v hv
        have e := hf hv
        simp only [mem_insert, mem_singleton] at e ⊢
        grind only)]
      exact h2
  · rw [size j k w (by
      intro v hv
      have e := hf hv
      simp only [mem_insert, mem_singleton] at e ⊢
      grind only)]
    exact h3

def wide (n : ℕ) (lab : Fin s → V) : Prop :=
  (∀ i, i ≤ n → a i ∈ Set.range lab) ∧
  (∀ j, j ≤ 4*n → b j ∈ Set.range lab) ∧
   ∀ k, k ≤ 4*n → c k ∈ Set.range lab

def hit (n : ℕ) (lab : Fin s → V) (x y z : V) : Prop :=
  ∃ i j k, lab i = x ∧ lab j = y ∧ lab k = z ∧
    {i,j,k} ∈ step^[runTime (seed n lab)] (seed n lab)

variable {lab : Fin s → V}

lemma hit.start (hx : x ∈ Set.range lab) (hy : y ∈ Set.range lab) (hz : z ∈ Set.range lab)
    (h : rel n 0 x y z) : hit n lab x y z := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨k,rfl⟩ := hz
  exact ⟨i,j,k,rfl,rfl,rfl,iter_extensive _ _ (seed_mem h)⟩

lemma hit.swap (h : hit n lab x y z) : hit n lab y x z := by
  obtain ⟨i,j,k,hi,hj,hk,hf⟩ := h
  refine ⟨j,i,k,hj,hi,hk,?_⟩
  rwa [insert_comm]

lemma hit.flip (h : hit n lab x y z) : hit n lab x z y := by
  obtain ⟨i,j,k,hi,hj,hk,hf⟩ := h
  refine ⟨i,k,j,hi,hk,hj,?_⟩
  rwa [show ({i,k,j} : Finset _) = {i,j,k} by ext; simp [or_comm]]

lemma hit.go (h : hit n lab x y w) (hz : z ∈ Set.range lab) (hx : rel n 0 x z w)
    (hy : rel n 0 y z w) : hit n lab x y z := by
  obtain ⟨i,j,r,rfl,rfl,rfl,h1⟩ := h
  obtain ⟨k,rfl⟩ := hz
  have H := clock_bound lab n _ h1
  refine ⟨i,j,k,rfl,rfl,rfl,fill (runtime_fixed _) (ne_of_apply_ne lab H.diff)
    (ne_of_apply_ne lab hx.diff) (ne_of_apply_ne lab H.flip.diff)
    (ne_of_apply_ne lab hy.diff) (ne_of_apply_ne lab H.swap.flip.diff)
    (ne_of_apply_ne lab hx.swap.flip.diff) h1 ?_ ?_⟩
  · exact iter_extensive _ _ (seed_mem hx)
  · exact iter_extensive _ _ (seed_mem hy)

lemma hit.bound (h : hit n lab (a n) (b (4*n)) (c (4*n))) :
    (2*n+1)*spanN n ≤ runTime (seed n lab) := by
  obtain ⟨i,j,k,hi,hj,hk,hf⟩ := h
  have H := clock_bound lab n _ hf
  rw [hi,hj,hk,rel] at H
  have u := H.2.2.2
  unfold time at u
  rw [sweep_last] at u
  unfold sweep at u
  rw [if_pos (by omega), show 4*n/2=2*n by omega] at u
  rw [Nat.add_mul,one_mul]
  exact u

lemma turn_le (m j : ℕ) : turn m j ≤ m := by unfold turn; split <;> omega
lemma flat_double (i : ℕ) : flat (2*i) := by unfold flat; omega

lemma travel {Q : ℕ → Prop} {i : ℕ} (hi : i ≤ n) (h : Q i)
    (adv : ∀ u v, near u v → u ≤ n → v ≤ n → Q u → Q v) : ∀ j ≤ n, Q j := by
  have start : Q 0 := by
    have h' : ∀ l, l ≤ n → Q l → Q 0 := by
      intro l
      induction l with
      | zero => exact fun _ h0 => h0
      | succ l ih =>
        intro hl q
        exact ih (by omega) (adv _ _ (.inr rfl) hl (by omega) q)
    exact h' i hi h
  intro j
  induction j with
  | zero => exact fun _ => start
  | succ j ih =>
    intro hj
    exact adv _ _ (.inl rfl) (by omega) hj (ih (by omega))

lemma row {i j k : ℕ} (wideL : wide n lab) (hi : i ≤ n) (hj : flat j) (hk : flat k)
    (h : hit n lab (a i) (b j) (c k)) :
    ∀ i' ≤ n, hit n lab (a i') (b j) (c k) := by
  refine travel (Q := fun r => hit n lab (a r) (b j) (c k)) hi h ?_
  intro u v huv _ hv old
  have H := old.swap.flip.go (wideL.1 v hv) (by rw [rel]; exact ⟨huv.sym,hj⟩)
    (by rw [rel]; exact ⟨huv.sym,hk⟩)
  exact H.flip.swap

lemma row_step {i j j' k : ℕ} (wideL : wide n lab) (hj : j' ≤ 4*n)
    (hb : down n j j' i) (hk : flat k) (h : hit n lab (a i) (b j) (c k)) :
    hit n lab (a i) (b j') (c k) := by
  exact (h.flip.go (wideL.2.1 _ hj) (by rw [rel]; exact hb.rev)
    (by rw [rel]; exact ⟨hb.1.sym,hk⟩)).flip

lemma layer_step {i j k k' : ℕ} (wideL : wide n lab) (hk : k' ≤ 4*n)
    (ha : down n k k' i) (hb : down (4*n) k k' j) (h : hit n lab (a i) (b j) (c k)) :
    hit n lab (a i) (b j) (c k') :=
  h.go (wideL.2.2 _ hk) (by rw [rel]; exact ha.rev) (by rw [rel]; exact hb.rev)

def filled (n : ℕ) (lab : Fin s → V) (k : ℕ) : Prop :=
  ∀ j ≤ 2*n, ∀ i ≤ n, hit n lab (a i) (b (2*j)) (c k)

lemma fill_layer {k j i : ℕ} (wideL : wide n lab) (hk : flat k) (hj : j ≤ 2*n) (hi : i ≤ n)
    (h : hit n lab (a i) (b (2*j)) (c k)) : filled n lab k := by
  refine travel (Q := fun p => ∀ r ≤ n, hit n lab (a r) (b (2*p)) (c k)) hj
    (row wideL hi (flat_double j) hk h) ?_
  intro u v huv huN hv hu
  let mid := u+v
  let r := turn n mid
  have hr : r ≤ n := turn_le _ _
  have h1 : down n (2*u) mid r := by
    refine ⟨?_,.inl (flat_double _), .inr rfl⟩
    unfold near at *
    unfold mid
    omega
  have h2 : down n mid (2*v) r := by
    refine ⟨?_,.inr rfl,.inl (flat_double _)⟩
    unfold near at *
    unfold mid
    omega
  have hm : mid ≤ 4*n := by
    unfold mid
    unfold near at huv
    omega
  have hmid := row_step wideL hm h1 hk (hu r hr)
  have hv' := row_step wideL (by omega : 2*v ≤ 4*n) h2 hk hmid
  exact row wideL hr (flat_double _) hk hv'

lemma fill_grid (wideL : wide n lab) : ∀ j ≤ 2*n, filled n lab (2*j) := by
  have h0 : hit n lab (a 0) (b 0) (c 0) := by
    apply hit.start (wideL.1 _ (Nat.zero_le _)) (wideL.2.1 _ (Nat.zero_le _))
      (wideL.2.2 _ (Nat.zero_le _))
    rw [rel]
    exact ⟨.inl rfl,.inl rfl,.inl rfl,by simp [time,sweep]⟩
  have start : filled n lab 0 := fill_layer (j := 0) wideL rfl (Nat.zero_le _) (Nat.zero_le _) h0
  intro j
  induction j with
  | zero => exact fun _ => start
  | succ j ih =>
    intro hj
    let m := 2*j+1
    let i := turn n m
    let p := turn (2*n) m
    have hi : i ≤ n := turn_le _ _
    have hp : p ≤ 2*n := turn_le _ _
    have eq : 2*p = turn (4*n) m := by
      unfold p turn
      split <;> omega
    have h₁ (d : ℕ) : down d (2*j) m (turn d m) :=
      ⟨.inl rfl, .inl (flat_double _), .inr rfl⟩
    have h₂ (d : ℕ) : down d m (2*(j+1)) (turn d m) :=
      ⟨.inl (by unfold m; omega), .inr rfl, .inl (flat_double _)⟩
    have hmid := layer_step wideL (show m ≤ 4*n by unfold m; omega)
      (h₁ n) (by rw [eq]; exact h₁ _) (ih (by omega) p hp i hi)
    exact fill_layer wideL (flat_double _) hp hi (layer_step wideL (by omega)
      (h₂ n) (by rw [eq]; exact h₂ _) hmid)

def layout (n : ℕ) (u : Fin (9*n+3)) : V :=
  if u.val ≤ n then a u.val
  else if u.val ≤ 5*n+1 then b (u.val - (n+1))
  else c (u.val - (5*n+2))

lemma layout_wide (n : ℕ) : wide n (layout n) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    refine ⟨⟨i,by omega⟩,?_⟩
    simp [layout,hi]
  · intro j hj
    refine ⟨⟨n+1+j,by omega⟩,?_⟩
    dsimp [layout]
    split_ifs <;> (congr 1; omega)
  · intro k hk
    refine ⟨⟨5*n+2+k,by omega⟩,?_⟩
    dsimp [layout]
    split_ifs <;> (congr 1; omega)

lemma lower (n : ℕ) : (2*n+1)*spanN n ≤ runTime (seed n (layout n)) := by
  have h := fill_grid (layout_wide n) (2*n) le_rfl (2*n) le_rfl n le_rfl
  rw [show 2*(2*n)=4*n by omega] at h
  exact h.bound

end LongProcess

open LongProcess

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_02940.main) := by
  rintro ⟨C,h⟩
  let n := 36*C+1
  have hn : 0 < n := by unfold n; omega
  have bad := (lower n).trans (h _ _ seed_uniform)
  have small : C * (9*n+3)^2 < (2*n+1)*spanN n := by
    calc
      _ ≤ C * (12*n)^2 := by gcongr; omega
      _ = 4*(36*C)*n^2 := by ring
      _ < 4*n*n^2 := by gcongr; unfold n; omega
      _ ≤ (2*n+1)*spanN n := by
        unfold spanN
        nlinarith [sq_nonneg (n : ℤ)]
  exact (not_lt_of_ge bad) small
