import OMAStatements.S_oeis_a006946

-- Problem: A006946: Independence number of de Bruijn graph of order n on two symbols.
-- Upstream: formal-conjectures statements/oeis-a006946.lean:0 (declaration OMA.S_oeis_a006946.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Assembled from merged oeis-a006946.R2 (@honggyu420), R2.H1 (@liquidk), R2.H2.R1 (@BulletproofXXII)
-- and leaf R2.H2.R1.H2.R2.H2 by @damred (PR #304175), whose comparison lemma covers every even n >= 4.

/-! A binary word and its complement have the same successive XORs. The two
lifts of the all-one word are alternating and adjacent. This is the sole
conflict over one fiber. An extremal odd-order set symmetric in every other
fiber therefore projects to the conjectured even-order optimum. -/
namespace OMA.R_oeis_a006946_R2
open OMA.S_oeis_a006946

/-- The odd-order formula for the simple graph, with constant words allowed. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n →
  2 * indepNum n + binaryNecklaces n = 2 ^ n + 2

/-- In the next odd graph one can choose a maximum set containing exactly one
alternating word and closed under bitwise complement at nonalternating words. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Even n →
  ∃ T : Finset (Fin (n+1) → Bool), isIndependent T ∧ T.card = indepNum (n+1) ∧
    (∀ u ∈ T, (fun i : Fin n => u i.castSucc ^^ u i.succ) ≠ (fun _ => true) →
      (fun i => !(u i)) ∈ T) ∧
    (∃ u ∈ T, (fun i : Fin n => u i.castSucc ^^ u i.succ) = (fun _ => true) ∧
      (fun i => !(u i)) ∉ T)



lemma sizes_bounded (n : ℕ) : BddAbove {k : ℕ | ∃ S : Finset (Fin n → Bool), isIndependent S ∧ S.card = k} := by
  refine ⟨Fintype.card (Fin n → Bool), ?_⟩
  rintro k ⟨S, _, rfl⟩
  exact Finset.card_le_univ S

lemma maximum_exists (n : ℕ) :
    ∃ S : Finset (Fin n → Bool), isIndependent S ∧ S.card = indepNum n := by
  apply Nat.sSup_mem _ (sizes_bounded n)
  exact ⟨0, ∅, by intro u hu; simp at hu, by simp⟩

lemma le_independence {n : ℕ} {S : Finset (Fin n → Bool)} (hS : isIndependent S) :
    S.card ≤ indepNum n := le_csSup (sizes_bounded n) ⟨S,hS,rfl⟩

lemma card_double {X Y : Type*} [DecidableEq Y] (S : Finset X)
    (P : Y → X) (L : X → Bool → Y)
    (hl : ∀ x b, P (L x b) = x) (hne : ∀ x, L x false ≠ L x true) :
    (S.biUnion fun x => {L x false, L x true}).card = 2*S.card := by
  classical
  rw [Finset.card_biUnion]
  · simp [hne, Nat.mul_comm]
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have left : P v = i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> apply hl
    have right : P v = j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> apply hl
    exact hij (left.symm.trans right)

lemma upper_from_cover {n : ℕ}
    (P : (Fin (n+1) → Bool) → Fin n → Bool)
    (L : (Fin n → Bool) → Bool → Fin (n+1) → Bool)
    (hl : ∀ x b, P (L x b) = x) (hne : ∀ x, L x false ≠ L x true)
    (desc : ∀ {u v}, shiftsTo u v → shiftsTo (P u) (P v))
    (same : ∀ {u v}, u ≠ v → P u = P v → shiftsTo u v → P u = fun _ => true) :
    2 * indepNum n ≤ indepNum (n+1) + 1 := by
  classical
  obtain ⟨S,hS,hcard⟩ := maximum_exists n
  let T := S.biUnion fun x => {L x false, L x true}
  let z := L (fun _ => true) false
  have members {u} (hu : u ∈ T) : P u ∈ S ∧ (u = L (P u) false ∨ u = L (P u) true) := by
    obtain ⟨x,hx,hu⟩ := Finset.mem_biUnion.mp hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [hl, hx]
  have contradictShift {u v} (hu : u ∈ T.erase z) (hv : v ∈ T.erase z)
      (huv : u ≠ v) (hs : shiftsTo u v) : False := by
    obtain ⟨uz,ut⟩ := Finset.mem_erase.mp hu
    obtain ⟨vz,vt⟩ := Finset.mem_erase.mp hv
    obtain ⟨us,ul⟩ := members ut
    obtain ⟨vs,vl⟩ := members vt
    by_cases eq : P u = P v
    · have pu := same huv eq hs
      have pv := eq.symm.trans pu
      rw [pu] at ul
      rw [pv] at vl
      rcases ul with h | h
      · exact uz h
      rcases vl with h' | h'
      · exact vz h'
      exact huv (h.trans h'.symm)
    · exact hS _ us _ vs ⟨eq, Or.inl (desc hs)⟩
  have hInd : isIndependent (T.erase z) := by
    intro u hu v hv huv
    rcases huv.2 with hs | hs
    · exact contradictShift hu hv huv.1 hs
    · exact contradictShift hv hu huv.1.symm hs
  have hle := le_independence hInd
  have hT : T.card = 2 * indepNum n := (card_double S P L hl hne).trans (by rw [hcard])
  by_cases hz : z ∈ T
  · rw [Finset.card_erase_of_mem hz] at hle
    omega
  · rw [Finset.erase_eq_of_notMem hz] at hle
    omega

lemma lower_from_cover {n : ℕ}
    (P : (Fin (n+1) → Bool) → Fin n → Bool)
    (L : (Fin n → Bool) → Bool → Fin (n+1) → Bool)
    (hl : ∀ x b, P (L x b) = x) (hne : ∀ x, L x false ≠ L x true)
    (allL : ∀ u, u = L (P u) false ∨ u = L (P u) true)
    (fromLift : ∀ {u y}, shiftsTo (P u) y → ∃ v, P v = y ∧ shiftsTo u v)
    (toLift : ∀ {x v}, shiftsTo x (P v) → ∃ u, P u = x ∧ shiftsTo u v)
    (T : Finset (Fin (n+1) → Bool)) (hT : isIndependent T)
    (full : ∀ u ∈ T, P u ≠ (fun _ => true) → ∀ v, P v = P u → v ∈ T)
    (one : ∃ u ∈ T, ∃ v, v ∉ T ∧ P u = (fun _ => true) ∧ P v = P u) :
    T.card + 1 ≤ 2 * indepNum n := by
  classical
  let S := T.image P
  have contradictShift {x y} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
      (hs : shiftsTo x y) : False := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    by_cases h : P v = (fun _ => true)
    · have h' : P u ≠ fun _ => true := fun eq => hxy (eq.trans h.symm)
      obtain ⟨u',he,hs'⟩ := toLift hs
      exact hT _ (full u hu h' u' he) _ hv
        ⟨fun eq => hxy (he.symm.trans (congrArg P eq)), Or.inl hs'⟩
    · obtain ⟨v',he,hs'⟩ := fromLift hs
      exact hT _ hu _ (full v hv h v' he)
        ⟨fun eq => hxy ((congrArg P eq).trans he), Or.inl hs'⟩
  have hS : isIndependent S := by
    intro x hx y hy hxy
    rcases hxy.2 with hs | hs
    · exact contradictShift hx hy hxy.1 hs
    · exact contradictShift hy hx hxy.1.symm hs
  obtain ⟨u, hu, v, hv, _, he⟩ := one
  let V := S.biUnion fun x => {L x false,L x true}
  have liftMem {w} (hw : P w ∈ S) : w ∈ V := by
    apply Finset.mem_biUnion.mpr
    refine ⟨P w,hw,?_⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using allL w
  have hsub : insert v T ⊆ V := by
    apply Finset.insert_subset
    · apply liftMem
      rw [he]
      exact Finset.mem_image_of_mem _ hu
    · intro w hw
      exact liftMem (Finset.mem_image_of_mem _ hw)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hv] at hc
  have hV : V.card = 2*S.card := card_double S P L hl hne
  have hSm := le_independence hS
  omega


/-- Equality in the two-sheeted cover bound is forced by the extremizer
specified in H2. The covering map drops a word's initial bit and retains
the XOR of each adjacent pair. Its inverse is fixed by the initial bit. -/
lemma cover_equation (h2 : H2) {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    2 * indepNum n = indepNum (n+1) + 1 := by
  classical
  let deriv (u : Fin (n+1) → Bool) (i : Fin n) : Bool :=
    Bool.xor (u i.castSucc) (u i.succ)

  let liftWord (x : Fin n → Bool) (b : Bool) (i : Fin (n+1)) : Bool :=
    Fin.induction b (fun j prev => Bool.xor prev (x j)) i

  have lift_zero (x : Fin n → Bool) (b : Bool) : liftWord x b 0 = b := by
    simp [liftWord]

  have lift_next (x : Fin n → Bool) (b : Bool) (i : Fin n) :
      liftWord x b i.succ = Bool.xor (liftWord x b i.castSucc) (x i) := by
    simp [liftWord]

  have xor_cancel_l' (a b c : Bool) (h : Bool.xor a b = Bool.xor a c) : b=c := by
    cases a <;> cases b <;> cases c <;> simp_all

  have xor_repeat (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
    cases a <;> cases b <;> decide

  have deriv_lift (x : Fin n → Bool) (b : Bool) : deriv (liftWord x b) = x := by
    funext i
    change Bool.xor (liftWord x b i.castSucc) (liftWord x b i.succ) = x i
    rw [lift_next, xor_repeat]

  have eq_of_deriv_head {u v : Fin (n+1) → Bool}
      (hf : deriv u = deriv v) (hh : u 0 = v 0) : u = v := by
    funext i
    induction i using Fin.induction with
    | zero => exact hh
    | succ i ih =>
      have h := congrFun hf i
      change Bool.xor (u i.castSucc) (u i.succ) = Bool.xor (v i.castSucc) (v i.succ) at h
      rw [ih] at h
      exact xor_cancel_l' _ _ _ h

  have lift_deriv (u : Fin (n+1) → Bool) : liftWord (deriv u) (u 0) = u := by
    exact eq_of_deriv_head (deriv_lift _ _) (lift_zero _ _)

  have lift_inj (x : Fin n → Bool) {b c : Bool} (h : liftWord x b = liftWord x c) : b=c := by
    simpa only [lift_zero] using congrFun h 0

  have fiber_iff (x : Fin n → Bool) (u : Fin (n+1) → Bool) :
      deriv u=x ↔ u=liftWord x false ∨ u=liftWord x true := by
    constructor
    · intro h
      have e := (lift_deriv u).symm
      rw [h] at e
      cases h0 : u 0
      · exact Or.inl (by simpa only [h0] using e)
      · exact Or.inr (by simpa only [h0] using e)
    · rintro (rfl|rfl) <;> exact deriv_lift _ _

  have deriv_compl (u : Fin (n+1) → Bool) :
      deriv (fun i => !(u i)) = deriv u := by
    funext i
    change ((!u i.castSucc) ^^ (!u i.succ)) = (u i.castSucc ^^ u i.succ)
    cases u i.castSucc <;> cases u i.succ <;> rfl

  have eq_or_compl {u v : Fin (n+1) → Bool} (hf : deriv u = deriv v) :
      v=u ∨ v = fun i => !(u i) := by
    by_cases hh : v 0 = u 0
    · exact Or.inl (eq_of_deriv_head hf.symm hh)
    · apply Or.inr
      apply eq_of_deriv_head (hf.symm.trans (deriv_compl u).symm)
      cases ha : u 0 <;> cases hb : v 0 <;> simp_all

  have deriv_shifts {u v : Fin (n+1) → Bool} (hs : shiftsTo u v) :
      shiftsTo (deriv u) (deriv v) := by
    intro i hi
    dsimp only [deriv]
    have h0 := hs i (by omega)
    have h1 := hs (i+1) (by omega)
    exact congrArg₂ Bool.xor h0 h1

  have shifts_of_deriv (hn : 0<n) {u v : Fin (n+1) → Bool}
      (hs : shiftsTo (deriv u) (deriv v)) (hh : u ⟨1,by omega⟩ = v 0) : shiftsTo u v := by
    intro j hj
    induction j with
    | zero => exact hh
    | succ j ih =>
      have hprev := ih (by omega)
      have hx := hs j (by omega)
      change Bool.xor (u ⟨j+1,by omega⟩) (u ⟨j+2,by omega⟩) =
        Bool.xor (v ⟨j,by omega⟩) (v ⟨j+1,by omega⟩) at hx
      rw [hprev] at hx
      exact xor_cancel_l' _ _ _ hx

  have lift_from (hn : 0<n) {u : Fin (n+1) → Bool} {y : Fin n → Bool}
      (hs : shiftsTo (deriv u) y) : ∃ v, deriv v = y ∧ shiftsTo u v := by
    refine ⟨liftWord y (u ⟨1,by omega⟩), deriv_lift _ _, shifts_of_deriv hn ?_ ?_⟩
    · simpa only [deriv_lift] using hs
    · simp only [lift_zero]

  have lift_to (hn : 0<n) {v : Fin (n+1) → Bool} {x : Fin n → Bool}
      (hs : shiftsTo x (deriv v)) : ∃ u, deriv u = x ∧ shiftsTo u v := by
    let i : Fin n := ⟨0,hn⟩
    let b := Bool.xor (x i) (v 0)
    refine ⟨liftWord x b, deriv_lift _ _, shifts_of_deriv hn ?_ ?_⟩
    · simpa only [deriv_lift] using hs
    · change liftWord x b i.succ = v 0
      rw [lift_next]
      change Bool.xor b (x i) = v 0
      dsimp [b]
      cases x i <;> cases v 0 <;> rfl

  have same_fiber_shift {u v : Fin (n+1) → Bool} (hne : u ≠ v)
      (hf : deriv u = deriv v) (hs : shiftsTo u v) : deriv u = fun _ => true := by
    rcases eq_or_compl hf with heq | heq
    · exact (hne heq.symm).elim
    · subst v
      funext i
      have hi := hs i.val (by have := i.isLt; omega)
      change u i.succ = !(u i.castSucc) at hi
      dsimp only [deriv]
      rw [hi]
      cases u i.castSucc <;> rfl

  have hd (x : Fin n → Bool) : liftWord x false ≠ liftWord x true := by
    intro eq
    exact Bool.false_ne_true (lift_inj x eq)
  have upper := upper_from_cover deriv liftWord deriv_lift hd (fun hs => deriv_shifts hs)
    (fun hu heq hs => same_fiber_shift hu heq hs)
  obtain ⟨T,hT,htcard,hclose,hmiss⟩ := h2 n hn he
  have full : ∀ u ∈ T, deriv u ≠ (fun _ => true) → ∀ v, deriv v = deriv u → v ∈ T := by
    intro u hu hnu v hv
    rcases eq_or_compl hv.symm with eq | eq
    · simpa only [eq] using hu
    · rw [eq]
      exact hclose u hu hnu
  obtain ⟨u,hu,hua,hm⟩ := hmiss
  have lower := lower_from_cover deriv liftWord deriv_lift hd
    (fun v => (fiber_iff _ _).mp rfl) (fun hs => lift_from (by omega) hs)
    (fun hs => lift_to (by omega) hs) T hT full
    ⟨u,hu,(fun i => !(u i)),hm,hua,deriv_compl _⟩
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006946.main := by
  intro h1 h2 n hn
  refine ⟨h1 n hn,?_⟩
  intro he
  have heq := cover_equation h2 hn he
  have ho : Odd (n+1) := by rcases he with ⟨k,hk⟩; exact ⟨k,by omega⟩
  have hnext := h1 (n+1) (by omega) ho
  omega

end OMA.R_oeis_a006946_R2


/-!
# Independence number of the binary de Bruijn graph at odd orders

For n = 2h+1, color each (n−1)-bit word u using the imaginary part of its
Fourier coefficient at frequency h. The n-words going from a positive prefix
to a negative suffix form an independent set. It excludes both nonconstant
neighbors of the all-one word, so that word can be added.

Count the cut by cyclic rotations. Along a nonzero Fourier orbit the angle
advances by 2πh/n. Lifting half-plane colors to integer half-turns proves
that there is exactly one monochromatic edge, with either choice on the axis.
For vanishing coefficients, the omitted bit is uniquely determined by the
remaining n−1 bits. This permits an alternating coloring of the projected
zero orbits with at most one monochromatic edge per orbit. The necklace
count, balance of the two cut directions, and the sharp upper bound now
give 2 * indepNum n + binaryNecklaces n = 2^n + 2.

Upper inequality: Lichiardopol, Discrete Mathematics 306 (2006),
https://doi.org/10.1016/j.disc.2005.10.032.
The Lean upper bound and necklace identification below are adapted from
@BulletproofXXII's note #505395 and PR #120579 (commit e757c08d14a548e209c46a2662265c29f0eb0a85).
The Fourier construction was published by Ragnar Groot Koerkamp in October
2026, crediting Bryce Kille (https://curiouscoding.nl/posts/optimal-sampling/).
For the previously published statement for simple graphs, see @honggyu420:
https://github.com/honggyu420/open-math-agents/blob/83845f9828c85eab4cafc9dee85a71b7bd637c01/research/debruijn-independence/odd-proof.md
This file supplies a Lean formalization of that known result.
Source: https://oeis.org/A006946
-- Credit: @liquidk
-/
-- uses note #505395

/-! Parity and the single missing edge in a saturated odd rotation cycle. -/

namespace OddCycleParityScout

private def equalEdges (g : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => g i = g (i + 1)

private theorem card_equalEdges_succ (g : ℕ → Bool) (n : ℕ) :
    (equalEdges g (n + 1)).card = (equalEdges g n).card + (if g n = g (n + 1) then 1 else 0) := by
  unfold equalEdges
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases eq : g n = g (n + 1)
  · simp [eq]
  · simp [eq]

private theorem equal_edge_parity (g : ℕ → Bool) (n : ℕ) :
    ((g n).toNat + n + (equalEdges g n).card) % 2 = (g 0).toNat % 2 := by
  induction n with
  | zero => simp [equalEdges]
  | succ n previous =>
    rw [card_equalEdges_succ]
    cases first : g n <;> cases second : g (n + 1) <;> simp_all [Bool.toNat] <;> omega

/-- With equal endpoints and even length, a path with at most one nonalternating
edge has none. -/
theorem alternates_on_even_path (g : ℕ → Bool) (n : ℕ) (even_length : Even n)
    (ends : g n = g 0)
    (one_gap : ∀ i < n, ∀ j < n, g i = g (i + 1) → g j = g (j + 1) → i = j) :
    ∀ i < n, g (i + 1) = !g i := by
  have few : (equalEdges g n).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    have mi := Finset.mem_filter.mp hi
    have mj := Finset.mem_filter.mp hj
    exact one_gap i (Finset.mem_range.mp mi.1) j (Finset.mem_range.mp mj.1) mi.2 mj.2
  have parity := equal_edge_parity g n
  rw [ends] at parity
  obtain ⟨k, hk⟩ := even_length
  have empty : (equalEdges g n).card = 0 := by omega
  intro i hi
  have different : g i ≠ g (i + 1) := fun eq =>
    (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, eq⟩⟩).ne' empty
  cases a : g i <;> cases b : g (i + 1) <;> simp_all

/-- If independent selected vertices cover all but one edge of a cycle, the
predecessor and successor of any remaining edge are both omitted, at a unique position. -/
theorem at_most_one_equal_edge {V : Type*} [Fintype V] [DecidableEq V] (next : Equiv.Perm V)
    (g : V → Bool) (independent : ∀ x, g x = true → g (next x) = false)
    (saturated : 2 * (Finset.univ.filter fun x => g x = true).card + 1 = Fintype.card V) :
    ∀ x y, g x = g (next x) → g y = g (next y) → x = y := by
  let chosen := Finset.univ.filter fun x => g x = true
  let predecessor := chosen.map next.symm.toEmbedding
  let remaining : Finset V := Finset.univ \ (chosen ∪ predecessor)
  have in_chosen (x : V) : x ∈ chosen ↔ g x = true := by simp [chosen]
  have in_predecessor (x : V) : x ∈ predecessor ↔ g (next x) = true := by
    constructor
    · intro h
      obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp h
      have forward : next x = y := by simpa using (congrArg next eq).symm
      rw [forward]
      exact (in_chosen y).mp hy
    · intro hx
      exact Finset.mem_map.mpr ⟨next x, (in_chosen _).mpr hx, next.symm_apply_apply _⟩
  have apart : Disjoint chosen predecessor := Finset.disjoint_left.mpr fun x hx hy =>
    Bool.false_ne_true ((independent x ((in_chosen x).mp hx)).symm.trans ((in_predecessor x).mp hy))
  have remaining_card : remaining.card = 1 := by
    change 2 * chosen.card + 1 = Fintype.card V at saturated
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint apart, Finset.card_map]
    omega
  have gap (x : V) (eq : g x = g (next x)) : x ∈ remaining := by
    have omitted : g x ≠ true := fun selected => Bool.false_ne_true
      ((selected.symm.trans (eq.trans (independent x selected))).symm)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun member =>
      (Finset.mem_union.mp member).elim (fun hc => omitted ((in_chosen x).mp hc))
        (fun hp => omitted (eq.trans ((in_predecessor x).mp hp)))⟩
  exact fun x y hx hy =>
    Finset.card_le_one.mp (by omega : remaining.card ≤ 1) x (gap x hx) y (gap y hy)

/-- A rotation-invariant block can contain at most half its vertices from an independent set. -/
theorem card_inter_le_half {V : Type*} [DecidableEq V] (next : Equiv.Perm V)
    (vertices selected : Finset V) (invariant : ∀ x ∈ vertices, next x ∈ vertices)
    (independent : ∀ x ∈ selected ∩ vertices, next x ∉ selected) :
    (selected ∩ vertices).card ≤ vertices.card / 2 := by
  let inside := selected ∩ vertices
  let moved := inside.map next.toEmbedding
  have disjoint : Disjoint inside moved := by
    refine Finset.disjoint_left.mpr ?_
    intro x in_inside in_moved
    obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp in_moved
    have h : next y = x := eq
    exact independent y hy (h.symm ▸ (Finset.mem_inter.mp in_inside).1)
  have subset : inside ∪ moved ⊆ vertices := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_inter.mp h).2
    · obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp h
      have h : next y = x := eq
      exact h ▸ invariant y (Finset.mem_inter.mp hy).2
  have bound := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_map] at bound
  change inside.card ≤ vertices.card / 2
  omega

/-- Sum the independent-set bound over a disjoint partition into invariant blocks. -/
theorem card_le_sum_half {I V : Type*} [DecidableEq V] (next : Equiv.Perm V)
    (labels : Finset I) (blocks : I → Finset V) (selected : Finset V)
    (covered : selected ⊆ labels.biUnion blocks)
    (separate : (↑labels : Set I).PairwiseDisjoint blocks)
    (invariant : ∀ i ∈ labels, ∀ x ∈ blocks i, next x ∈ blocks i)
    (independent : ∀ i ∈ labels, ∀ x ∈ selected ∩ blocks i, next x ∉ selected) :
    selected.card ≤ ∑ i ∈ labels, (blocks i).card / 2 := by
  have partition : selected = labels.biUnion (fun i => selected ∩ blocks i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.mp (covered hx)
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hx, hx'⟩⟩
    · rintro hx
      obtain ⟨i, _, hx'⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hx').1
  have separate' : (↑labels : Set I).PairwiseDisjoint (fun i => selected ∩ blocks i) := by
    intro i hi j hj no
    exact (separate hi hj no).mono Finset.inter_subset_right Finset.inter_subset_right
  calc
    selected.card = (labels.biUnion fun i => selected ∩ blocks i).card := congrArg Finset.card partition
    _ = ∑ i ∈ labels, (selected ∩ blocks i).card := Finset.card_biUnion separate'
    _ ≤ ∑ i ∈ labels, (blocks i).card / 2 := Finset.sum_le_sum fun i hi =>
      card_inter_le_half next (blocks i) selected (invariant i hi) (independent i hi)

end OddCycleParityScout

namespace DeBruijnNecklaceBurnside

private abbrev Words (n : ℕ) := ZMod n → Bool

private instance wordAction (n : ℕ) : AddAction (ZMod n) (Words n) where
  vadd g w x := w (x + g)
  zero_vadd w := by
    funext x
    change w (x + 0) = w x
    rw [add_zero]
  add_vadd g h w := by
    funext x
    change w (x + (g + h)) = w ((x + g) + h)
    rw [add_assoc]

lemma shift_apply {n : ℕ} (g : ZMod n) (w : Words n) (x : ZMod n) :
    (g +ᵥ w) x = w (x + g) := rfl

private noncomputable def fixedEquiv (n : ℕ) (g : ZMod n) :
    AddAction.fixedBy (Words n) g ≃ ((ZMod n ⧸ AddSubgroup.zmultiples g) → Bool) where
  toFun w := Quotient.lift (fun x => w.val x) (by
    intro x y hxy
    have hq : (QuotientAddGroup.mk x : ZMod n ⧸ AddSubgroup.zmultiples g) =
        QuotientAddGroup.mk y := Quotient.sound hxy
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hq)
    have hw := AddAction.mem_fixedBy_zsmul w.property j
    have hv := congrFun (AddAction.mem_fixedBy.mp hw) y
    rw [shift_apply, hj, add_sub_cancel] at hv
    exact hv)
  invFun f := ⟨fun x => f (QuotientAddGroup.mk x), by
    apply AddAction.mem_fixedBy.mpr
    funext x
    rw [shift_apply]
    apply congrArg f
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simp⟩
  left_inv w := by apply Subtype.ext; rfl
  right_inv f := by funext q; induction q using Quotient.inductionOn; rfl

lemma quotient_card (n : ℕ) [NeZero n] (g : ZMod n) :
    Nat.card (ZMod n ⧸ AddSubgroup.zmultiples g) = n / addOrderOf g := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples g)
  rw [Nat.card_zmod, Nat.card_zmultiples] at h
  have hp := addOrderOf_pos g
  have hdiv := congrArg (fun k => k / addOrderOf g) h
  rw [Nat.mul_div_cancel _ hp] at hdiv
  exact hdiv.symm

lemma fixed_card (n : ℕ) [NeZero n] (g : ZMod n) :
    Nat.card (AddAction.fixedBy (Words n) g) = 2 ^ (n / addOrderOf g) := by
  classical
  let := Fintype.ofFinite (ZMod n ⧸ AddSubgroup.zmultiples g)
  rw [Nat.card_congr (fixedEquiv n g), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, ← Nat.card_eq_fintype_card, quotient_card]

private abbrev Necklaces (n : ℕ) := AddAction.orbitRel.Quotient (ZMod n) (Words n)

lemma sum_fixedBy (n : ℕ) [NeZero n] :
    (∑ g : ZMod n, 2 ^ (n / addOrderOf g)) =
      ∑ d ∈ n.divisors, Nat.totient d * 2 ^ (n / d) := by
  classical
  have hdvd (g : ZMod n) : addOrderOf g ∣ n := by
    simpa using addOrderOf_dvd_natCard g
  calc
    _ = ∑ d ∈ n.divisors, ∑ g ∈ Finset.univ.filter (fun g : ZMod n => addOrderOf g = d),
          2 ^ (n / addOrderOf g) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := addOrderOf)
        (fun g _ => Nat.mem_divisors.mpr ⟨hdvd g, NeZero.ne n⟩) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_const_nat (m := 2 ^ (n / d)) (fun g hg => by rw [(Finset.mem_filter.mp hg).2])]
      congr 1
      exact IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod n)
        (by simpa using (Nat.mem_divisors.mp hd).1)

theorem card_necklaces (n : ℕ) [NeZero n] :
    Nat.card (Necklaces n) = OMA.S_oeis_a006946.binaryNecklaces n := by
  classical
  let this (g : ZMod n) := Fintype.ofFinite (AddAction.fixedBy (Words n) g)
  let this : Fintype (Necklaces n) := Fintype.ofFinite _
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod n) (Words n)
  simp only [← Nat.card_eq_fintype_card, fixed_card, Nat.card_zmod] at h
  rw [sum_fixedBy] at h
  unfold OMA.S_oeis_a006946.binaryNecklaces
  rw [h, Nat.mul_div_cancel _ (NeZero.pos n)]

end DeBruijnNecklaceBurnside

namespace DeBruijnOddRuns

private def advance {n : ℕ} (k : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp] theorem advance_val {n : ℕ} (k : ℕ) (i : Fin n) :
    (advance k i).val = (i.val + k) % n := rfl

@[simp] theorem advance_zero {n : ℕ} (i : Fin n) : advance 0 i = i :=
  Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

theorem advance_add {n : ℕ} (a b : ℕ) (i : Fin n) :
    advance (a + b) i = advance b (advance a i) := by
  apply Fin.ext
  simp [Nat.add_assoc]

theorem advance_comm {n : ℕ} (a b : ℕ) (i : Fin n) :
    advance a (advance b i) = advance b (advance a i) := by
  rw [← advance_add, ← advance_add, Nat.add_comm]

private theorem finRotate_eq_advance {n : ℕ} (i : Fin n) :
    finRotate n i = advance 1 i := by
  have := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', advance_val, Nat.add_mod_mod]

private def rotate (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun w i := w (finRotate n i)
  invFun w i := w ((finRotate n).symm i)
  left_inv w := funext fun i => congrArg w ((finRotate n).apply_symm_apply i)
  right_inv w := funext fun i => congrArg w ((finRotate n).symm_apply_apply i)

theorem rotate_pow_apply {n : ℕ} (k : ℕ) (w : Fin n → Bool) (i : Fin n) :
    ((rotate n ^ k) w) i = w (advance k i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((rotate n ^ k) w) (finRotate n i) = _
    rw [ih, finRotate_eq_advance, Nat.add_comm k 1, advance_add]

theorem rotate_pow_length (n : ℕ) : rotate n ^ n = 1 := by
  ext w i
  rw [rotate_pow_apply]
  change w (advance n i) = w i
  congr 1
  exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

/-- The word 0^(n-2j)(10)^j, in left-to-right coordinate order. -/
private def runWord (n j : ℕ) (i : Fin n) : Bool :=
  decide (n - 2 * j ≤ i.val ∧ (i.val - (n - 2 * j)) % 2 = 0)

theorem runWord_true_iff {n j : ℕ} (i : Fin n) :
    runWord n j i = true ↔ n - 2 * j ≤ i.val ∧ (i.val - (n - 2 * j)) % 2 = 0 := by
  simp [runWord]

theorem runWord_false_iff {n j : ℕ} (i : Fin n) :
    runWord n j i = false ↔ ¬(n - 2 * j ≤ i.val ∧ (i.val - (n - 2 * j)) % 2 = 0) := by
  simp [runWord]

/-- The first one is the only one whose cyclic two-step predecessor is zero. -/
theorem runWord_marker {n j : ℕ} (hj : 0 < j) (hp : 2 * j < n) (i : Fin n) :
    (runWord n j i = true ∧ runWord n j (advance (n - 2) i) = false) ↔
      i.val = n - 2 * j := by
  rw [runWord_true_iff, runWord_false_iff, advance_val]
  have hi := i.isLt
  constructor
  · rintro ⟨⟨h, parity⟩, omitted⟩
    by_contra! neq
    have gap : n - 2 * j + 2 ≤ i.val := by omega
    have hsum : i.val + (n - 2) = (i.val - 2) + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 2 < n)] at omitted
    exact omitted ⟨by omega, by omega⟩
  · intro eq
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases h : i.val < 2
    · have e : i.val + (n - 2) = n - 1 := by omega
      rw [e, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      omega
    · have e : i.val + (n - 2) = (i.val - 2) + n := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 2 < n)]
      omega

private theorem runWord_pow_fixed {n j k : ℕ} (hj : 0 < j) (hp : 2 * j < n) (hk : k < n)
    (h : (rotate n ^ k) (runWord n j) = runWord n j) : k = 0 := by
  let i : Fin n := ⟨n - 2 * j, by omega⟩
  obtain ⟨ha, hb⟩ := (runWord_marker hj hp i).mpr rfl
  have ha' := congrFun h i
  have hb' := congrFun h (advance (n - 2) i)
  rw [rotate_pow_apply] at ha' hb'
  rw [advance_comm k (n - 2)] at hb'
  have eq := (runWord_marker hj hp (advance k i)).mp ⟨ha'.trans ha, hb'.trans hb⟩
  have hmod : (n - 2 * j) + k ≡ (n - 2 * j) + 0 [MOD n] := by
    change (i.val + k) % n = (i.val + 0) % n
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    exact eq
  have := Nat.ModEq.add_left_cancel' (n - 2 * j) hmod
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hk] using this

/-- Every nontrivial 0^(n-2j)(10)^j has its full rotation orbit. -/
theorem runWord_rotations_injective {n j : ℕ} (hj : 0 < j) (hp : 2 * j < n) :
    Function.Injective (fun k : Fin n => (rotate n ^ k.val) (runWord n j)) := by
  suffices ordered : ∀ {k l : Fin n}, k.val ≤ l.val →
      (rotate n ^ k.val) (runWord n j) = (rotate n ^ l.val) (runWord n j) → k = l by
    intro k l h
    rcases le_total k.val l.val with hle | hle
    · exact ordered hle h
    · exact (ordered hle h.symm).symm
  intro k l hle h
  have he : l.val = k.val + (l.val - k.val) := by omega
  rw [he, pow_add, Equiv.Perm.mul_apply] at h
  have eq := (rotate n ^ k.val).injective h
  have := runWord_pow_fixed hj hp (by have := l.isLt; omega) eq.symm
  exact Fin.ext (by omega)

end DeBruijnOddRuns

namespace DeBruijnOddRuns

theorem advance_eq_finRotate {n : ℕ} (i : Fin n) : advance 1 i = finRotate n i := by
  have := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', advance_val, Nat.add_mod_mod]

theorem rotate_pow_residue (n k : ℕ) : rotate n ^ (k % n) = rotate n ^ k := by
  calc
    rotate n ^ (k % n) = rotate n ^ (k % n + n * (k / n)) := by
      rw [pow_add, pow_mul, rotate_pow_length, one_pow, mul_one]
    _ = rotate n ^ k := congrArg (rotate n ^ ·) (Nat.mod_add_div k n)

theorem rotate_next {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    (rotate n ^ (advance 1 i).val) w = rotate n ((rotate n ^ i.val) w) := by
  rw [advance_val, rotate_pow_residue, pow_succ', Equiv.Perm.mul_apply]

theorem finRotate_ne_self {n : ℕ} (hn : 1 < n) (i : Fin n) : finRotate n i ≠ i := by
  intro eq
  rw [← advance_eq_finRotate] at eq
  have he : i.val + 1 ≡ i.val + 0 [MOD n] := by
    simpa only [Nat.ModEq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt, advance_val] using
      (congrArg Fin.val eq)
  have := Nat.ModEq.add_left_cancel' i.val he
  simp [Nat.ModEq, Nat.mod_eq_of_lt hn] at this

/-- Two omitted endpoints of an even wrapped path through a saturated cycle force
every other interior position, starting at zero. -/
theorem fill_even_interval {n last : ℕ} (hlast : last < n) (g : Fin n → Bool)
    (even_length : Even (last + 1))
    (start_false : g ⟨n - 1, by omega⟩ = false)
    (last_false : g ⟨last, hlast⟩ = false)
    (independent : ∀ i, g i = true → g (finRotate n i) = false)
    (saturated : 2 * (Finset.univ.filter fun x => g x = true).card + 1 = n) :
    ∀ i : Fin n, i.val < last → Even i.val → g i = true := by
  let first : Fin n := ⟨n - 1, by omega⟩
  let path (t : ℕ) := g (advance t first)
  have hstart : path 0 = false := by simpa [path, first] using start_false
  have from_first (i : Fin n) : advance (i.val + 1) first = i := by
    apply Fin.ext
    rw [advance_val, show first.val + (i.val + 1) = i.val + n by dsimp [first]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hlast' : path (last + 1) = false := by
    change g (advance (last + 1) first) = false
    rw [from_first ⟨last, hlast⟩]
    exact last_false
  have hstep (t : ℕ) : advance (t + 1) first = finRotate n (advance t first) := by
    rw [advance_add, advance_eq_finRotate]
  have hgap := OddCycleParityScout.at_most_one_equal_edge (finRotate n) g independent
    (by simpa only [Fintype.card_fin] using saturated)
  have unique_gap : ∀ i < last + 1, ∀ j < last + 1,
      path i = path (i + 1) → path j = path (j + 1) → i = j := by
    intro i hi j hj eqi eqj
    have a := hgap (advance i first) (advance j first)
      (by simpa only [path, hstep] using eqi) (by simpa only [path, hstep] using eqj)
    have he : first.val + i ≡ first.val + j [MOD n] := by
      exact congrArg Fin.val a
    have h := Nat.ModEq.add_left_cancel' first.val he
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i < n),
      Nat.mod_eq_of_lt (by omega : j < n)] using h
  have alternates := OddCycleParityScout.alternates_on_even_path path (last + 1) even_length
    (hlast'.trans hstart.symm) unique_gap
  have values (t : ℕ) (ht : t ≤ last + 1) : path t = decide (t % 2 = 1) := by
    induction t with
    | zero => simp [hstart]
    | succ t ih =>
      rw [alternates t (by omega), ih (by omega)]
      by_cases parity : t % 2 = 1
      · have next : (t + 1) % 2 ≠ 1 := by omega
        simp [parity, next]
      · have next : (t + 1) % 2 = 1 := by omega
        simp [parity, next]
  intro i hi hEven
  have oddStep : (i.val + 1) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hEven
    omega
  have checked := values (i.val + 1) (by omega)
  change g (advance (i.val + 1) first) = decide ((i.val + 1) % 2 = 1) at checked
  simpa only [from_first, oddStep, decide_true] using checked

end DeBruijnOddRuns

namespace DeBruijnOddChain

open OMA.S_oeis_a006946 DeBruijnOddRuns

private theorem prev_index {n i : ℕ} (hi : i < n) :
    (i + (n - 1)) % n = if i = 0 then n - 1 else i - 1 := by
  by_cases h : i = 0
  · simp [h, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  · rw [if_neg h, show i + (n - 1) = (i - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i - 1 < n)]

private theorem add_mod_ne_start {n p i : ℕ} (hp : p < n) (hi : 0 < i) (hin : i < n) :
    (i + p) % n ≠ p := by
  intro h
  have eq : p + i ≡ p + 0 [MOD n] := by
    simpa [Nat.ModEq, Nat.add_comm p i, Nat.mod_eq_of_lt hp] using h
  have := Nat.ModEq.add_left_cancel' p eq
  simp [Nat.ModEq, Nat.mod_eq_of_lt hin, hi.ne'] at this

private theorem initial_edges {n : ℕ} (hn : 2 < n) :
    deBruijnAdj (fun _ => false) ((rotate n ^ (n - 1)) (runWord n 1)) ∧
      deBruijnAdj ((rotate n ^ (n - 2)) (runWord n 1)) (fun _ => false) := by
  let a := (rotate n ^ (n - 1)) (runWord n 1)
  let b := (rotate n ^ (n - 2)) (runWord n 1)
  have zeroPrefix (i : ℕ) (hi : i + 1 < n) : a ⟨i, by omega⟩ = false := by
    change ((rotate n ^ (n - 1)) (runWord n 1)) _ = false
    rw [rotate_pow_apply, runWord_false_iff, advance_val]
    rw [prev_index (show i < n by omega)]
    split <;> omega
  have last : a ⟨n - 1, by omega⟩ = true := by
    change ((rotate n ^ (n - 1)) (runWord n 1)) _ = true
    rw [rotate_pow_apply, runWord_true_iff, advance_val, prev_index (by omega)]
    simp only [if_neg (by omega : n - 1 ≠ 0)]
    omega
  have first : b ⟨0, by omega⟩ = true := by
    change ((rotate n ^ (n - 2)) (runWord n 1)) _ = true
    rw [rotate_pow_apply, runWord_true_iff, advance_val]
    simp [Nat.mod_eq_of_lt (show n - 2 < n by omega)]
  have overlap (i : ℕ) (hi : i + 1 < n) :
      b ⟨i + 1, hi⟩ = a ⟨i, by omega⟩ := by
    change ((rotate n ^ (n - 2)) (runWord n 1)) _ = ((rotate n ^ (n - 1)) (runWord n 1)) _
    rw [rotate_pow_apply, rotate_pow_apply]
    apply congrArg (runWord n 1)
    apply Fin.ext
    simp only [advance_val]
    rw [show i + 1 + (n - 2) = i + (n - 1) by omega]
  refine ⟨⟨?_, Or.inl (fun i hi => (zeroPrefix i hi).symm)⟩,
    ⟨?_, Or.inl (fun i hi => (overlap i hi).trans (zeroPrefix i hi))⟩⟩
  · intro e
    exact Bool.false_ne_true ((congrFun e ⟨n - 1, by omega⟩).trans last)
  · intro e
    exact Bool.false_ne_true ((congrFun e ⟨0, by omega⟩).symm.trans first)

private theorem step_edges {n j : ℕ} (hj : 0 < j) (hp : 2 * (j + 1) < n) :
    deBruijnAdj (runWord n j) ((rotate n ^ (n - 1)) (runWord n (j + 1))) ∧
      deBruijnAdj ((rotate n ^ (n - 2 * j - 2)) (runWord n (j + 1)))
        ((rotate n ^ (n - 2 * j - 1)) (runWord n j)) := by
  let p := n - 2 * j
  have p_lt : p < n := by dsimp [p]; omega
  have p_ge : 3 ≤ p := by dsimp [p]; omega
  have next_p : n - 2 * (j + 1) = p - 2 := by dsimp [p]; omega
  have old_p : n - 2 * j = p := rfl
  have first_shift : shiftsTo (runWord n j) ((rotate n ^ (n - 1)) (runWord n (j + 1))) := by
    intro i hi
    rw [rotate_pow_apply]
    apply Bool.eq_iff_iff.mpr
    rw [runWord_true_iff, runWord_true_iff, advance_val, Fin.val_mk, Fin.val_mk,
      prev_index (by omega), next_p]
    split <;> dsimp [p] at * <;> omega
  have second_shift : shiftsTo ((rotate n ^ (p - 2)) (runWord n (j + 1)))
      ((rotate n ^ (p - 1)) (runWord n j)) := by
    intro i hi
    rw [rotate_pow_apply, rotate_pow_apply]
    apply Bool.eq_iff_iff.mpr
    rw [runWord_true_iff, runWord_true_iff, advance_val, advance_val, Fin.val_mk, Fin.val_mk,
      next_p, old_p, show i + (p - 1) = (i + 1) + (p - 2) by omega]
    have ne := add_mod_ne_start (p := p - 2) (by omega) (by omega : 0 < i + 1) hi
    omega
  refine ⟨⟨?_, Or.inl first_shift⟩, ⟨?_, Or.inl second_shift⟩⟩
  · intro e
    let i : Fin n := ⟨n - 1, by omega⟩
    have a : runWord n j i = false := by
      rw [runWord_false_iff]
      dsimp [i]
      omega
    have b : ((rotate n ^ (n - 1)) (runWord n (j + 1))) i = true := by
      rw [rotate_pow_apply, runWord_true_iff, advance_val, prev_index i.isLt]
      dsimp [i]
      rw [if_neg (by omega : n - 1 ≠ 0)]
      omega
    exact Bool.false_ne_true (a.symm.trans ((congrFun e i).trans b))
  · intro e
    let i : Fin n := ⟨0, by omega⟩
    have a : ((rotate n ^ (p - 2)) (runWord n (j + 1))) i = true := by
      rw [rotate_pow_apply, runWord_true_iff, advance_val, next_p]
      dsimp [i]
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 2 < n)]
      omega
    have b : ((rotate n ^ (p - 1)) (runWord n j)) i = false := by
      rw [rotate_pow_apply, runWord_false_iff, advance_val, old_p]
      dsimp [i]
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < n)]
      omega
    exact Bool.false_ne_true (b.symm.trans ((congrFun e i).symm.trans a))

/-- Saturation measured via one copy of the complete rotation orbit. -/
private def Saturated {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) : Prop :=
  2 * (Finset.univ.filter fun i : Fin n => (rotate n ^ i.val) w ∈ S).card + 1 = n

theorem saturated_iff_inter {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool)
    (hinj : Function.Injective (fun i : Fin n => (rotate n ^ i.val) w)) :
    Saturated S w ↔ 2 * (S ∩ Finset.univ.image (fun i : Fin n => (rotate n ^ i.val) w)).card + 1 = n := by
  let f (i : Fin n) := (rotate n ^ i.val) w
  have eq : S ∩ Finset.univ.image f = (Finset.univ.filter fun i : Fin n => f i ∈ S).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hS, hIm⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hIm
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hS⟩, rfl⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨hs, Finset.mem_image.mpr ⟨i, hu, rfl⟩⟩
  change Saturated S w ↔ 2 * (S ∩ Finset.univ.image f).card + 1 = n
  rw [eq, Finset.card_image_of_injective _ hinj]
  rfl

theorem shifts_rotate {n : ℕ} (w : Fin n → Bool) : shiftsTo w (rotate n w) := by
  intro i hi
  change w ⟨i + 1, hi⟩ = w (finRotate n ⟨i, by omega⟩)
  rw [← advance_eq_finRotate]
  apply congrArg w
  apply Fin.ext
  simp [Nat.mod_eq_of_lt hi]

private theorem independent_cycle {n : ℕ} (hn : 1 < n) {S : Finset (Fin n → Bool)}
    (hS : isIndependent S) (w : Fin n → Bool)
    (hinj : Function.Injective (fun i : Fin n => (rotate n ^ i.val) w))
    (i : Fin n) (hi : (rotate n ^ i.val) w ∈ S) :
    (rotate n ^ (finRotate n i).val) w ∉ S := by
  intro hv
  apply hS _ hi _ hv
  refine ⟨fun he => finRotate_ne_self hn i (hinj he).symm, Or.inl ?_⟩
  rw [← advance_eq_finRotate]
  rw [rotate_next]
  exact shifts_rotate _

private theorem parity_offset {n j : ℕ} (hn : Odd n) (hj : 2 * j < n) :
    Even (n - 2 * j + 1) := by
  obtain ⟨m, hm⟩ := hn
  exact ⟨m - j + 1, by omega⟩

/-- Under saturation of the indicated run-family, the all-zero vertex forces
the even rotations in the initial zero run of each family member. -/
theorem force_initial_even_rotations {n : ℕ} (hn : Odd n) (hn3 : 2 < n)
    {S : Finset (Fin n → Bool)} (hS : isIndependent S) (hz : (fun _ => false) ∈ S)
    (sat : ∀ j : ℕ, 0 < j → 2 * j < n → Saturated S (runWord n j)) :
    ∀ (j : ℕ), 0 < j → 2 * j < n →
      ∀ i : Fin n, i.val < n - 2 * j → Even i.val → (rotate n ^ i.val) (runWord n j) ∈ S := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj hjn i hi he
    let w := runWord n (j + 1)
    let last := n - 2 * (j + 1)
    let g (k : Fin n) : Bool := decide ((rotate n ^ k.val) w ∈ S)
    have hlast : last < n := by dsimp [last]; omega
    have independent (k : Fin n) (hk : g k = true) : g (finRotate n k) = false := by
      apply decide_eq_false_iff_not.mpr
      exact independent_cycle (by omega) hS w (runWord_rotations_injective hj hjn) k
        (of_decide_eq_true hk)
    have sat' : 2 * (Finset.univ.filter fun k => g k = true).card + 1 = n := by
      simpa only [g, decide_eq_true_eq, w, Saturated] using sat (j + 1) hj hjn
    have endpoints : (rotate n ^ (n - 1)) w ∉ S ∧ (rotate n ^ last) w ∉ S := by
      by_cases hj0 : j = 0
      · subst j
        obtain ⟨a, b⟩ := initial_edges hn3
        exact ⟨fun h => hS _ hz _ h a, fun h => hS _ h _ hz b⟩
      · have ha : runWord n j ∈ S := by
          let z : Fin n := ⟨0, by omega⟩
          simpa [z] using ih (by omega) (by omega) z (by dsimp [z]; omega)
            (show Even 0 by decide)
        let old : Fin n := ⟨n - 2 * j - 1, by omega⟩
        have evenOld : Even old.val := by
          obtain ⟨m, hm⟩ := hn
          refine ⟨m - j, ?_⟩
          dsimp [old]
          omega
        have hb := ih (by omega) (by omega) old (by dsimp [old]; omega) evenOld
        obtain ⟨a, b⟩ := step_edges (by omega : 0 < j) hjn
        have heq : last = n - 2 * j - 2 := by dsimp [last]; omega
        exact ⟨fun h => hS _ ha _ h a, fun h => hS _ (heq ▸ h) _ hb b⟩
    exact of_decide_eq_true (fill_even_interval hlast g (parity_offset hn hjn)
      (decide_eq_false_iff_not.mpr endpoints.1) (decide_eq_false_iff_not.mpr endpoints.2)
      independent sat' i hi he)

/-- The bitwise complement is an involutive permutation of the words. -/
private def complement (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv _ := funext fun _ => Bool.not_not _
  right_inv _ := funext fun _ => Bool.not_not _

@[simp] theorem complement_apply {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    complement n w i = !(w i) := rfl

private theorem complement_involution {n : ℕ} (w : Fin n → Bool) :
    complement n (complement n w) = w := funext fun _ => Bool.not_not _

private def complemented {n : ℕ} (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  S.map (complement n).toEmbedding

private theorem mem_complemented {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) :
    w ∈ complemented S ↔ complement n w ∈ S := by
  constructor
  · intro hw
    obtain ⟨v, hv, h⟩ := Finset.mem_map.mp hw
    change complement n v = w at h
    rw [← h, complement_involution]
    exact hv
  · intro hw
    exact Finset.mem_map.mpr ⟨complement n w, hw, complement_involution w⟩

private theorem independent_complemented {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : isIndependent S) : isIndependent (complemented S) := by
  intro u hu v hv hadj
  apply hS _ ((mem_complemented S u).mp hu) _ ((mem_complemented S v).mp hv)
  exact ⟨fun he => hadj.1 ((complement n).injective he),
    hadj.2.imp (fun h i hi => congrArg (!·) (h i hi)) (fun h i hi => congrArg (!·) (h i hi))⟩

private theorem complement_rotate {n : ℕ} (w : Fin n → Bool) (k : ℕ) :
    complement n ((rotate n ^ k) w) = (rotate n ^ k) (complement n w) := by
  funext i
  simp only [rotate_pow_apply, complement_apply]

private theorem saturated_complemented {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) :
    Saturated (complemented S) w ↔ Saturated S (complement n w) := by
  simp only [Saturated, mem_complemented, complement_rotate]

private theorem alternating_word_adj {n m : ℕ} (hn : n = 2 * m + 1) :
    deBruijnAdj (runWord n m) (complement n (runWord n m)) := by
  have shape (i : Fin n) : runWord n m i = decide (i.val % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    rw [runWord_true_iff, decide_eq_true_eq, show n - 2 * m = 1 by omega]
    omega
  refine ⟨?_, Or.inl ?_⟩
  · intro e
    have h := congrFun e ⟨0, by omega⟩
    simp [shape] at h
  · intro i hi
    rw [complement_apply, shape, shape]
    change decide ((i + 1) % 2 = 1) = !decide (i % 2 = 1)
    by_cases h : i % 2 = 1
    · have next : (i + 1) % 2 ≠ 1 := by omega
      simp [h, next]
    · have next : (i + 1) % 2 = 1 := by omega
      simp [h, next]

/-- With both constants selected, not every full rotation orbit can be saturated. -/
theorem two_constants_force_defect {n : ℕ} (hn : Odd n) (hn3 : 2 < n)
    {S : Finset (Fin n → Bool)} (hS : isIndependent S)
    (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (sat : ∀ w : Fin n → Bool, Function.Injective (fun i : Fin n => (rotate n ^ i.val) w) →
      Saturated S w) :
    False := by
  obtain ⟨m, hm⟩ := hn
  have odd : Odd n := ⟨m, hm⟩
  have zero_compl : (fun _ => false) ∈ complemented S := by
    exact (mem_complemented S _).mpr ho
  have satRun (j : ℕ) (hj : 0 < j) (hjn : 2 * j < n) : Saturated S (runWord n j) :=
    sat _ (runWord_rotations_injective hj hjn)
  have satCompl (j : ℕ) (hj : 0 < j) (hjn : 2 * j < n) :
      Saturated (complemented S) (runWord n j) := by
    apply (saturated_complemented S _).mpr
    apply sat
    intro i k eq
    apply runWord_rotations_injective hj hjn
    apply (complement n).injective
    simpa only [complement_rotate] using eq
  let z : Fin n := ⟨0, by omega⟩
  have zlt : z.val < n - 2 * m := by dsimp [z]; omega
  have evenZ : Even z.val := show Even 0 by decide
  have a : runWord n m ∈ S := by
    simpa [z] using force_initial_even_rotations odd hn3 hS hz satRun m (by omega)
      (by omega) z zlt evenZ
  have b : runWord n m ∈ complemented S := by
    simpa [z] using force_initial_even_rotations odd hn3 (independent_complemented hS) zero_compl satCompl
      m (by omega) (by omega) z zlt evenZ
  exact hS _ a _ ((mem_complemented S _).mp b) (alternating_word_adj (by omega))

end DeBruijnOddChain

namespace DeBruijnCycleUpper

open OMA.S_oeis_a006946 DeBruijnOddRuns DeBruijnOddChain Equiv.Perm
open scoped BigOperators

private abbrev Word (n : ℕ) := Fin n → Bool

private theorem fixed_iff_constants {n : ℕ} (hn : 0 < n) (w : Word n) :
    rotate n w = w ↔ w = (fun _ => false) ∨ w = (fun _ => true) := by
  constructor
  · intro fixed
    let z : Fin n := ⟨0, hn⟩
    have value (i : Fin n) : w i = w z := by
      have atzero := congrFun (pow_apply_eq_self_of_apply_eq_self fixed i.val) z
      rw [rotate_pow_apply] at atzero
      have eq : advance i.val z = i := Fin.ext (by simp [z, Nat.mod_eq_of_lt i.isLt])
      rwa [eq] at atzero
    cases h : w z
    · exact Or.inl (funext fun i => (value i).trans h)
    · exact Or.inr (funext fun i => (value i).trans h)
  · rintro (rfl | rfl) <;> rfl

private theorem factor_length_dvd {n : ℕ} {c : Equiv.Perm (Word n)}
    (hc : c ∈ (rotate n).cycleFactorsFinset) : c.support.card ∣ n := by
  obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  exact ((isCycleOn_support_of_mem_cycleFactorsFinset hc).pow_apply_eq hx).mp (by simp [rotate_pow_length])

private theorem full_orbit_factor {n : ℕ} (hn : 1 < n) (w : Word n)
    (inj : Function.Injective (fun i : Fin n => (rotate n ^ i.val) w)) :
    ∃ c ∈ (rotate n).cycleFactorsFinset,
      c.support = Finset.univ.image (fun i : Fin n => (rotate n ^ i.val) w) := by
  classical
  have moved : w ∈ (rotate n).support := by
    rw [mem_support]
    intro eq
    have h : (⟨1, hn⟩ : Fin n) = ⟨0, by omega⟩ := inj (by simpa using eq)
    exact Nat.one_ne_zero (congrArg Fin.val h)
  let c := (rotate n).cycleOf w
  have hc : c ∈ (rotate n).cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr moved
  have hw : w ∈ c.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc w).mp rfl
  have cycle := isCycleOn_support_of_mem_cycleFactorsFinset hc
  refine ⟨c, hc, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := cycle.exists_pow_eq hw hx
    have bound := Nat.le_of_dvd (by omega : 0 < n) (factor_length_dvd hc)
    exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
  · intro hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    have h := (zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
      (g := rotate n) (c := ⟨c, hc⟩) (x := w) (m := (k.val : ℤ))).mpr hw
    simpa using h

/-- The odd necklace upper bound expressed using permutation cycle factors. -/
theorem odd_cycle_upper {n : ℕ} (hn : Odd n) (hn3 : 2 < n) :
    2 * indepNum n + ((rotate n).cycleFactorsFinset.card + 2) ≤ 2 ^ n + 2 := by
  classical
  obtain ⟨S, independent, maximal⟩ := OMA.R_oeis_a006946_R2.maximum_exists n
  let R := rotate n
  let C := R.cycleFactorsFinset
  let z : Word n := fun _ => false
  let o : Word n := fun _ => true
  have zo : z ≠ o := fun h => Bool.false_ne_true (congrFun h (⟨0, by omega⟩ : Fin n))
  let constants : Finset (Word n) := {z, o}
  have ccard : constants.card = 2 := by simp [constants, zo]
  have csupp : R.support = Finset.univ \ constants := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, constants, Finset.mem_insert,
      Finset.mem_singleton, mem_support, R, z, o]
    exact not_congr (fixed_iff_constants (by omega) w)
  have suppSize : R.support.card + 2 = 2 ^ n := by
    rw [csupp, Finset.card_sdiff_of_subset (Finset.subset_univ _), ccard, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have : 2 ≤ 2 ^ n := by
      exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have factorsSeparate : (↑C : Set (Equiv.Perm (Word n))).PairwiseDisjoint support := by
    intro a ha b hb ne
    exact (cycleFactorsFinset_pairwise_disjoint R ha hb ne).disjoint_support
  have partition : R.support = C.biUnion support := by
    ext w
    rw [mem_support_iff_mem_support_of_mem_cycleFactorsFinset, Finset.mem_biUnion]
  have partSelected : S ∩ R.support = C.biUnion (fun c => S ∩ c.support) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hs, hr⟩ := Finset.mem_inter.mp hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp (partition ▸ hr)
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_inter.mpr ⟨hs, hw'⟩⟩
    · intro hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hs, hC⟩ := Finset.mem_inter.mp hw'
      exact Finset.mem_inter.mpr ⟨hs, partition.symm ▸ Finset.mem_biUnion.mpr ⟨c, hc, hC⟩⟩
  have cOdd (c : Equiv.Perm (Word n)) (hc : c ∈ C) : Odd c.support.card :=
    hn.of_dvd_nat (factor_length_dvd hc)
  let upper := ∑ c ∈ C, c.support.card / 2
  have sumCard : 2 * upper + C.card = R.support.card := by
    rw [partition, Finset.card_biUnion factorsSeparate]
    change 2 * (∑ c ∈ C, c.support.card / 2) + C.card = _
    have ones : (∑ _c ∈ C, (1 : ℕ)) = C.card := by simp
    rw [Finset.mul_sum, ← ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨m, hm⟩ := cOdd c hc
    omega
  have component (c : Equiv.Perm (Word n)) (hc : c ∈ C) :
      (S ∩ c.support).card ≤ c.support.card / 2 := by
    have cycle := isCycleOn_support_of_mem_cycleFactorsFinset hc
    apply OddCycleParityScout.card_inter_le_half R c.support S
    · intro x hx
      exact cycle.apply_mem_iff.mpr hx
    · intro x hx hy
      have hpart := Finset.mem_inter.mp hx
      have he : c x = R x := (mem_cycleFactorsFinset_iff.mp hc).2 x hpart.2
      have hne : x ≠ R x := (mem_support.mp hpart.2).symm.trans_eq he
      exact independent _ hpart.1 _ hy ⟨hne, Or.inl (DeBruijnOddChain.shifts_rotate x)⟩
  have selectedSeparate : (↑C : Set (Equiv.Perm (Word n))).PairwiseDisjoint
      (fun c => S ∩ c.support) := by
    intro a ha b hb ne
    exact (factorsSeparate ha hb ne).mono Finset.inter_subset_right Finset.inter_subset_right
  have selSum : (S ∩ R.support).card = ∑ c ∈ C, (S ∩ c.support).card := by
    rw [partSelected, Finset.card_biUnion selectedSeparate]
  have nonconstantBound : (S ∩ R.support).card ≤ upper := by
    rw [selSum]
    exact Finset.sum_le_sum component
  have constantSubset : S \ R.support ⊆ constants := by
    intro x hx
    obtain ⟨_, hnc⟩ := Finset.mem_sdiff.mp hx
    by_contra he
    exact hnc (by simp [csupp, he])
  have constantBound := Finset.card_le_card constantSubset
  rw [ccard] at constantBound
  have cardinal := Finset.card_inter_add_card_sdiff S R.support
  have bound : S.card ≤ upper + 1 := by
    by_contra! tooMany
    have satEq : (S ∩ R.support).card = upper := by omega
    have cEq : S \ R.support = constants :=
      Finset.eq_of_subset_of_card_le constantSubset (by rw [ccard]; omega)
    have zeroIn : z ∈ S := (Finset.mem_sdiff.mp (cEq.symm ▸ (by simp [constants] : z ∈ constants))).1
    have oneIn : o ∈ S := (Finset.mem_sdiff.mp (cEq.symm ▸ (by simp [constants] : o ∈ constants))).1
    apply two_constants_force_defect hn hn3 independent zeroIn oneIn
    intro w inj
    obtain ⟨c, hc, hcEq⟩ := full_orbit_factor (by omega) w inj
    have eqSums : (∑ c ∈ C, (S ∩ c.support).card) = ∑ c ∈ C, c.support.card / 2 :=
      selSum.symm.trans satEq
    have satC := (Finset.sum_eq_sum_iff_of_le component).mp eqSums c hc
    have fullSize : c.support.card = n := by
      rw [hcEq, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    apply (saturated_iff_inter S w inj).mpr
    rw [← hcEq, satC, fullSize]
    obtain ⟨k, hk⟩ := hn
    omega
  change 2 * indepNum n + (C.card + 2) ≤ 2 ^ n + 2
  omega

end DeBruijnCycleUpper

namespace DeBruijnOrbitIdentification

open DeBruijnOddRuns Equiv.Perm DeBruijnNecklaceBurnside

private abbrev Word (n : ℕ) := Fin n → Bool

private def coordinates (n : ℕ) [NeZero n] : Fin n ≃+ ZMod n := by
  let : CommRing (Fin n) := Fin.instCommRing n
  exact (ZMod.finEquiv n).toAddEquiv

private def indexedWords (n : ℕ) [NeZero n] : Words n ≃ Word n where
  toFun w i := w (coordinates n i)
  invFun w i := w ((coordinates n).symm i)
  left_inv w := funext fun i => congrArg w ((coordinates n).apply_symm_apply i)
  right_inv w := funext fun i => congrArg w ((coordinates n).symm_apply_apply i)

private theorem shift_indexed {n : ℕ} [NeZero n] (g : ZMod n) (w : Words n) :
    indexedWords n (g +ᵥ w) =
      (rotate n ^ ((coordinates n).symm g).val) (indexedWords n w) := by
  funext i
  rw [rotate_pow_apply]
  let k := (coordinates n).symm g
  change w (coordinates n i + g) = w (coordinates n (advance k.val i))
  have e : advance k.val i = i + k := Fin.ext (by simp only [advance_val, Fin.val_add])
  rw [e, map_add, (coordinates n).apply_symm_apply g]

private theorem fixed_is_constant {n : ℕ} [NeZero n] (w : Word n)
    (fixed : rotate n w = w) : w = fun _ => w ⟨0, NeZero.pos n⟩ := by
  funext i
  let z : Fin n := ⟨0, NeZero.pos n⟩
  have e : advance i.val z = i := Fin.ext (by simp [z, Nat.mod_eq_of_lt i.isLt])
  have eq := congrFun (pow_apply_eq_self_of_apply_eq_self fixed i.val) z
  rwa [rotate_pow_apply, e] at eq

private abbrev Factors (n : ℕ) := {c : Equiv.Perm (Word n) // c ∈ (rotate n).cycleFactorsFinset}

private noncomputable def label {n : ℕ} [NeZero n] (w : Word n) : Bool ⊕ Factors n := by
  classical
  exact if h : w ∈ (rotate n).support then
    .inr ⟨(rotate n).cycleOf w, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
  else .inl (w ⟨0, NeZero.pos n⟩)

private theorem label_pow {n : ℕ} [NeZero n] (w : Word n) (k : ℕ) :
    label ((rotate n ^ k) w) = label w := by
  classical
  by_cases hm : w ∈ (rotate n).support
  · have hp : (rotate n ^ k) w ∈ (rotate n).support := pow_apply_mem_support.mpr hm
    simp only [label, dif_pos hm, dif_pos hp, Sum.inr.injEq, Subtype.mk.injEq]
    exact cycleOf_self_apply_pow (rotate n) k w
  · exact congrArg label (pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hm) k)

private theorem label_eq_exists_rotation {n : ℕ} [NeZero n] {w v : Word n}
    (h : label w = label v) : ∃ k : Fin n, (rotate n ^ k.val) v = w := by
  classical
  by_cases hw : w ∈ (rotate n).support <;> by_cases hv : v ∈ (rotate n).support
  · have eq : (rotate n).cycleOf w = (rotate n).cycleOf v := by
      simpa only [label, dif_pos hw, dif_pos hv, Sum.inr.injEq, Subtype.mk.injEq] using h
    let c := (rotate n).cycleOf v
    have hc : c ∈ (rotate n).cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr hv
    have av : v ∈ c.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc v).mp rfl
    have aw : w ∈ c.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc w).mp eq.symm
    have cyc := isCycleOn_support_of_mem_cycleFactorsFinset hc
    have dvd : c.support.card ∣ n := (cyc.pow_apply_eq av).mp (by simp [rotate_pow_length])
    obtain ⟨k, hk, he⟩ := cyc.exists_pow_eq av aw
    exact ⟨⟨k, hk.trans_le (Nat.le_of_dvd (NeZero.pos n) dvd)⟩, he⟩
  · simp [label, hw, hv] at h
  · simp [label, hw, hv] at h
  · have val : w ⟨0, NeZero.pos n⟩ = v ⟨0, NeZero.pos n⟩ := by
      simpa only [label, dif_neg hw, dif_neg hv, Sum.inl.injEq] using h
    have eq : w = v := (fixed_is_constant w (notMem_support.mp hw)).trans
      ((congrArg (fun b : Bool => fun _ : Fin n => b) val).trans
        (fixed_is_constant v (notMem_support.mp hv)).symm)
    exact ⟨⟨0, NeZero.pos n⟩, by simpa using eq.symm⟩

private theorem label_surjective (n : ℕ) [NeZero n] : Function.Surjective (@label n _) := by
  classical
  rintro (b | ⟨c, hc⟩)
  · refine ⟨fun _ => b, ?_⟩
    have fixed : rotate n (fun _ => b) = fun _ => b := rfl
    simp [label, mem_support, fixed]
  · obtain ⟨w, hw⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have hm : w ∈ (rotate n).support := mem_cycleFactorsFinset_support_le hc hw
    refine ⟨w, ?_⟩
    simp only [label, dif_pos hm, Sum.inr.injEq, Subtype.mk.injEq]
    exact (cycle_is_cycleOf hw hc).symm

private noncomputable def orbitLabel (n : ℕ) [NeZero n] : Necklaces n → Bool ⊕ Factors n :=
  Quotient.lift (fun x => label (indexedWords n x)) (by
    intro a b hab
    obtain ⟨k, rfl⟩ := AddAction.orbitRel_apply.mp hab
    rw [shift_indexed, label_pow])

private theorem orbitLabel_bijective (n : ℕ) [NeZero n] : Function.Bijective (orbitLabel n) := by
  constructor
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h a b =>
      intro eq
      change label (indexedWords n a) = label (indexedWords n b) at eq
      obtain ⟨k, hk⟩ := label_eq_exists_rotation eq
      apply Quotient.sound
      apply AddAction.orbitRel_apply.mpr
      refine ⟨coordinates n k, (indexedWords n).injective ?_⟩
      rw [shift_indexed, (coordinates n).symm_apply_apply]
      exact hk
  · intro y
    obtain ⟨w, hw⟩ := label_surjective n y
    refine ⟨Quotient.mk'' ((indexedWords n).symm w), ?_⟩
    change label (indexedWords n ((indexedWords n).symm w)) = y
    simpa using hw

theorem cycles_eq_necklaces (n : ℕ) [NeZero n] :
    (rotate n).cycleFactorsFinset.card + 2 = OMA.S_oeis_a006946.binaryNecklaces n := by
  classical
  let e := Equiv.ofBijective (orbitLabel n) (orbitLabel_bijective n)
  have he := Nat.card_congr e
  rw [card_necklaces n, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_coe] at he
  omega

end DeBruijnOrbitIdentification

namespace DeBruijnOddUpper

open OMA.S_oeis_a006946

/-- The Lichiardopol upper bound in the exact simple-graph and necklace conventions. -/
theorem upper_bound (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) :
    2 * indepNum n + binaryNecklaces n ≤ 2 ^ n + 2 := by
  by_cases small : n = 1
  · subst n
    obtain ⟨S, hS, hcard⟩ := OMA.R_oeis_a006946_R2.maximum_exists 1
    have bound : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      by_contra hne
      exact hS x hx y hy ⟨hne, Or.inl (by intro i hi; omega)⟩
    rw [show binaryNecklaces 1 = 2 by decide +kernel]
    norm_num
    omega
  · let : NeZero n := ⟨by omega⟩
    rw [← DeBruijnOrbitIdentification.cycles_eq_necklaces n]
    apply DeBruijnCycleUpper.odd_cycle_upper hodd
    obtain ⟨k, hk⟩ := hodd
    omega

/-- Once the upper bound is proved, the original odd conjecture reduces to its lower bound. -/
theorem from_lower
    (lower : ∀ n : ℕ, 1 ≤ n → Odd n → 2 ^ n + 2 ≤ 2 * indepNum n + binaryNecklaces n) :
    OMA.R_oeis_a006946_R2.H1 :=
  fun n hn hodd => le_antisymm (upper_bound n hn hodd) (lower n hn hodd)

end DeBruijnOddUpper


namespace OddBruijn
abbrev rotation := DeBruijnOddRuns.rotate
noncomputable abbrev orbitLabel {n : ℕ} [NeZero n] := @DeBruijnOrbitIdentification.label n _
theorem exists_rot_of_label_eq {n : ℕ} [NeZero n] {w v : Fin n → Bool}
    (he : orbitLabel w = orbitLabel v) : ∃ k : Fin n, (rotation n ^ k.val) v = w :=
  DeBruijnOrbitIdentification.label_eq_exists_rotation he

theorem labels_card (n : ℕ) [NeZero n] :
    Fintype.card (Bool ⊕ DeBruijnOrbitIdentification.Factors n) = OMA.S_oeis_a006946.binaryNecklaces n := by
  classical
  rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_coe, Nat.add_comm]
  exact DeBruijnOrbitIdentification.cycles_eq_necklaces _
end OddBruijn

namespace OddBruijn
open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2

abbrev Word (n : ℕ) := Fin n → Bool

def wordPrefix {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.castSucc
def suffix {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.succ
def ones (n : ℕ) : Word n := fun _ => true

def missingFirst (n : ℕ) : Word (n+1) := Fin.cases false (fun _ => true)
def missingLast (n : ℕ) : Word (n+1) := Fin.lastCases false (fun _ => true)

def cut {n : ℕ} (c : Word n → Bool) : Finset (Word (n+1)) :=
  Finset.univ.filter (fun w => c (wordPrefix w) = true ∧ c (suffix w) = false)

@[simp] lemma mem_cut {n} {c : Word n → Bool} {w} :
    w ∈ cut c ↔ c (wordPrefix w) = true ∧ c (suffix w) = false := by simp [cut]

lemma shift_iff {n : ℕ} {u v : Word (n+1)} : shiftsTo u v ↔ suffix u = wordPrefix v := by
  constructor
  · intro h
    funext i
    exact h i.val (by have := i.isLt; omega)
  · intro h i hi
    exact congrFun h ⟨i,by omega⟩

lemma cut_independent {n : ℕ} (c : Word n → Bool) : isIndependent (cut c) := by
  intro u hu v hv huv
  obtain ⟨pu,su⟩ := mem_cut.mp hu
  obtain ⟨pv,sv⟩ := mem_cut.mp hv
  rcases huv.2 with h | h
  · rw [shift_iff.mp h,pv] at su
    contradiction
  · rw [shift_iff.mp h,pu] at sv
    contradiction

lemma ones_not_mem_cut {n : ℕ} (c : Word n → Bool) : ones (n+1) ∉ cut c := by
  intro h
  obtain ⟨ha,hb⟩ := mem_cut.mp h
  change c (ones n) = true at ha
  change c (ones n) = false at hb
  simp_all

/-- An incoming nonconstant neighbor of the all-one word begins with zero.
Its prefix has exactly that zero. -/
lemma prefix_of_shift_into_ones {m : ℕ} {w : Word (m+2)} (hne : w ≠ ones _)
    (h : shiftsTo w (ones _)) : wordPrefix w = missingFirst m := by
  have hs : suffix w = ones (m+1) := shift_iff.mp h
  have h0 : w 0 = false := by
    cases hv : w 0
    · rfl
    · apply False.elim ∘ hne
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hv
      · exact congrFun hs j
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h0
  · simpa [missingFirst,wordPrefix,suffix,ones] using congrFun hs j.castSucc

/-- An outgoing nonconstant neighbor of the all-one word ends with zero.
Its suffix has exactly that zero. -/
lemma suffix_of_shift_out_of_ones {m : ℕ} {w : Word (m+2)} (hne : w ≠ ones _)
    (h : shiftsTo (ones _) w) : suffix w = missingLast m := by
  have hp : wordPrefix w = ones (m+1) := (shift_iff.mp h).symm
  have hl : w (Fin.last (m+1)) = false := by
    cases hv : w (Fin.last (m+1))
    · rfl
    · apply False.elim ∘ hne
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hv
      · exact congrFun hp j
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [missingLast,suffix] using hl
  · simpa [missingLast,suffix,wordPrefix,ones] using congrFun hp j.succ

/-- Adjoining the all-one word to a directed cut preserves independence
under two explicit boundary colors. -/
lemma cut_insert_independent {m : ℕ} (c : Word (m+1) → Bool)
    (hfirst : c (missingFirst m) = false) (hlast : c (missingLast m) = true) :
    isIndependent (insert (ones (m+2)) (cut c)) := by
  have safe {w} (hw : w ∈ cut c) : ¬ deBruijnAdj w (ones _) := by
    intro ⟨hne,hs⟩
    obtain ⟨cp,cs⟩ := mem_cut.mp hw
    rcases hs with hs | hs
    · rw [prefix_of_shift_into_ones hne hs,hfirst] at cp
      contradiction
    · rw [suffix_of_shift_out_of_ones hne hs,hlast] at cs
      contradiction
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | hu
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact huv.1 rfl
    · exact safe hv ⟨huv.1.symm,huv.2.symm⟩
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact safe hu huv
    · exact cut_independent c _ hu _ hv huv

lemma cut_plus_one_le {m : ℕ} (c : Word (m+1) → Bool)
    (hfirst : c (missingFirst m) = false) (hlast : c (missingLast m) = true) :
    (cut c).card + 1 ≤ indepNum (m+2) := by
  have h := le_independence (cut_insert_independent c hfirst hlast)
  rwa [Finset.card_insert_of_notMem (ones_not_mem_cut c)] at h

lemma formula_one : 2 * indepNum 1 + binaryNecklaces 1 = 2^1 + 2 := by
  obtain ⟨S,hS,hc⟩ := maximum_exists 1
  have hub : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hn
    exact hS _ hu _ hv ⟨hn,Or.inl (by intro i hi; omega)⟩
  have single : isIndependent ({ones 1} : Finset (Word 1)) := by
    intro u hu v hv h
    simp only [Finset.mem_singleton] at hu hv
    exact h.1 (hu.trans hv.symm)
  have hlow := le_independence single
  simp only [Finset.card_singleton] at hlow
  have hN : binaryNecklaces 1 = 2 := by decide
  omega

end OddBruijn

namespace OddBruijn
open OMA.S_oeis_a006946 DeBruijnOddChain

def Mono {n : ℕ} (c : Word n → Bool) (w : Word (n+1)) : Prop :=
  c (wordPrefix w) = c (suffix w)

/-- Distinct monochrome words have distinct rotation necklaces. -/
def UniqueMono {n : ℕ} (c : Word n → Bool) : Prop :=
  ∀ (w : Word (n+1)) (k : Fin (n+1)), Mono c w → Mono c ((rotation (n+1) ^ k.val) w) →
    (rotation (n+1) ^ k.val) w = w

lemma prefix_rotate {n : ℕ} (w : Word (n+1)) : wordPrefix (rotation (n+1) w) = suffix w :=
  (shift_iff.mp (shifts_rotate w)).symm

/-- Counting directed transitions and ties. Rotation balances the two directions. -/
theorem cut_balance {n : ℕ} (c : Word n → Bool) :
    2 * (cut c).card + (Finset.univ.filter (fun w : Word (n+1) => c (wordPrefix w) = c (suffix w))).card = 2 ^ (n+1) := by
  classical
  let p := fun w : Word (n+1) => c (wordPrefix w)
  let s := fun w : Word (n+1) => c (suffix w)
  have same : (∑ w, (if s w = true then 1 else 0 : ℕ)) =
      ∑ w, (if p w = true then 1 else 0 : ℕ) := by
    simpa only [p, s, prefix_rotate] using
      Equiv.sum_comp (rotation (n+1)) (fun w : Word (n+1) => if c (wordPrefix w) = true then (1 : ℕ) else 0)
  have localBalance (w : Word (n+1)) :
    2 * (if p w = true ∧ s w = false then 1 else 0 : ℕ) + (if p w = s w then 1 else 0) +
      (if s w = true then 1 else 0) = 1 + (if p w = true then 1 else 0) := by
    cases p w <;> cases s w <;> decide
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ => localBalance w)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, same,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at total
  have h := Nat.add_right_cancel total
  simpa only [p,s,cut,Finset.sum_boole,Nat.cast_id,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin] using h

/-- Each monochrome rotation edge labels a different necklace. Constant words are
included in both the domain and the orbit count. -/
theorem mono_le_necklaces {n : ℕ} (c : Word n → Bool) (hu : UniqueMono c) :
    (Finset.univ.filter (fun w : Word (n+1) => c (wordPrefix w) = c (suffix w))).card ≤
      binaryNecklaces (n+1) := by
  classical
  let M := Finset.univ.filter (fun w : Word (n+1) => c (wordPrefix w) = c (suffix w))
  let L := fun w : M => orbitLabel w.val
  have inj : Function.Injective L := by
    intro a b hab
    obtain ⟨k,hk⟩ := exists_rot_of_label_eq hab
    have ha : Mono c a.val := (Finset.mem_filter.mp a.property).2
    have hb : Mono c b.val := (Finset.mem_filter.mp b.property).2
    apply Subtype.ext
    have h := hu b.val k hb (hk ▸ ha)
    exact hk.symm.trans h
  have hc := Fintype.card_le_of_injective L inj
  rwa [Fintype.card_coe,labels_card] at hc

theorem formula_from_coloring {m : ℕ} (ho : Odd (m+2)) (c : Word (m+1) → Bool)
    (hf : c (missingFirst m) = false) (hl : c (missingLast m) = true)
    (hu : UniqueMono c) :
    2 * indepNum (m+2) + binaryNecklaces (m+2) = 2 ^ (m+2) + 2 := by
  have ub := DeBruijnOddUpper.upper_bound (m+2) (by omega) ho
  have lo := cut_plus_one_le c hf hl
  have bal := cut_balance c
  have tie := mono_le_necklaces c hu
  change 2 * (cut c).card + _ = 2 ^ (m+2) at bal
  change _ ≤ binaryNecklaces (m+2) at tie
  omega

theorem odd_from_colorings
    (h : ∀ m : ℕ, Odd (m+2) → ∃ c : Word (m+1) → Bool,
      c (missingFirst m) = false ∧ c (missingLast m) = true ∧ UniqueMono c) :
    OMA.R_oeis_a006946_R2.H1 := by
  rintro (_ | _ | m) hn ho
  · omega
  · exact formula_one
  · obtain ⟨c,hf,hl,hu⟩ := h m ho
    exact formula_from_coloring ho c hf hl hu

end OddBruijn

namespace DeBruijnGeometry

/-- In units of π, a colored point belongs to the closed unit interval indexed by an
integer of the corresponding parity. An integral phase allows either color. -/
lemma colored_interval (x : ℝ) (c : Bool)
    (hp : 0 < Real.sin (Real.pi * x) → c = true)
    (hm : Real.sin (Real.pi * x) < 0 → c = false) :
    ∃ m : ℤ, (m : ℝ) ≤ x ∧ x ≤ (m : ℝ) + 1 ∧ (c = true ↔ Even m) := by
  let m := ⌊x⌋
  have hlo : (m : ℝ) ≤ x := Int.floor_le _
  have hhi : x < (m : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases h : c = true ↔ Even m
  · exact ⟨m, hlo, hhi.le, h⟩
  have hx : x = (m : ℝ) := by
    by_contra hne
    have hu := lt_of_le_of_ne hlo (Ne.symm hne)
    have hsin : 0 < Real.sin (Real.pi * (x - m)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (by linarith)) (by nlinarith only [Real.pi_pos, mul_lt_mul_of_pos_left hhi Real.pi_pos])
    have heq : Real.sin (Real.pi * x) = (-1 : ℝ) ^ m * Real.sin (Real.pi * (x - m)) := by
      convert Real.sin_add_int_mul_pi (Real.pi * (x - m)) m using 2
      ring
    rcases Int.even_or_odd m with hev | hod
    · rw [hev.neg_one_zpow, one_mul] at heq
      exact h ⟨fun _ => hev, fun _ => hp (heq ▸ hsin)⟩
    · rw [hod.neg_one_zpow, neg_one_mul] at heq
      have hc := hm (by linarith)
      exact h (by simp [hc, Int.not_even_iff_odd.mpr hod])
  refine ⟨m - 1, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · simp only [Int.even_iff] at h ⊢
    cases c <;> simp_all <;> omega

/-- A regular (2h+1)-gon viewed in steps of h crosses a line through its center
on every edge except one. Ties at vertices on the line may be colored either way. -/
theorem polygon_equal_edges (h : ℕ) (hh : 0 < h) (u : ℝ) (c : ℕ → Bool)
    (period : c (2*h+1) = c 0)
    (hp : ∀ k : ℕ, 0 < Real.sin (Real.pi * (u + k * ((2*(h:ℝ))/(2*h+1)))) → c k = true)
    (hm : ∀ k : ℕ, Real.sin (Real.pi * (u + k * ((2*(h:ℝ))/(2*h+1)))) < 0 → c k = false) :
    ((Finset.range (2*h+1)).filter fun k => c k = c (k+1)).card = 1 := by
  let n := 2*h+1
  let d : ℝ := (2*h)/(2*h+1 : ℝ)
  let x (k : ℕ) : ℝ := u + k*d
  choose m hlo hhi hcolor using fun k => colored_interval (x k) (c k) (hp k) (hm k)
  have hden : 0 < 2*(h : ℝ)+1 := by positivity
  have hd0 : 0 < d := div_pos (by positivity) hden
  have hd1 : d < 1 := (div_lt_one hden).mpr (by linarith)
  have hstep (k : ℕ) : x (k+1) = x k + d := by simp [x, add_mul, add_assoc]
  have hend : x n = x 0 + 2*(h : ℝ) := by
    simp [x, n, d]
    field_simp
  have step (k : ℕ) : m (k+1) = m k ∨ m (k+1) = m k + 1 := by
    have hl := hlo k
    have hr := hhi k
    have hl' := hlo (k+1)
    have hr' := hhi (k+1)
    rw [hstep] at hl' hr'
    have h1 : m k < m (k+1) + 1 := by exact_mod_cast (show (m k : ℝ) < (m (k+1) : ℝ) + 1 by linarith)
    have h2 : m (k+1) < m k + 2 := by exact_mod_cast (show (m (k+1) : ℝ) < (m k : ℝ) + 2 by linarith)
    omega
  have hsame (j k : ℕ) : c j = c k ↔ (m j % 2 = 0 ↔ m k % 2 = 0) := by
    rw [← Int.even_iff, ← Int.even_iff, ← hcolor, ← hcolor]
    cases c j <;> cases c k <;> simp
  have endLift : m n = m 0 + 2 * (h : ℤ) := by
    have hl := hlo 0
    have hr := hhi 0
    have hl' := hlo n
    have hr' := hhi n
    rw [hend] at hl' hr'
    have low : m 0 + 2*(h : ℤ) ≤ m n + 1 := by exact_mod_cast (show (m 0 : ℝ) + 2*(h : ℝ) ≤ (m n : ℝ) + 1 by linarith)
    have high : m n ≤ m 0 + 2*(h : ℤ) + 1 := by exact_mod_cast (show (m n : ℝ) ≤ (m 0 : ℝ) + 2*(h : ℝ) + 1 by linarith)
    have hp := (hsame n 0).mp period
    omega
  have count (j : ℕ) : (((Finset.range j).filter fun k => c k = c (k+1)).card : ℤ) + (m j - m 0) = j := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain h | h := step j
      · have hc : c j = c (j+1) := (hsame _ _).mpr (by rw [h])
        have hn : j ∉ (Finset.range j).filter (fun k => c k = c (k+1)) := by simp
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hc, Finset.card_insert_of_notMem hn]
        push_cast
        omega
      · have hc : c j ≠ c (j+1) := fun he => by
          have := (hsame _ _).mp he
          omega
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hc]
        push_cast
        omega
  have hc := count n
  rw [endLift] at hc
  dsimp [n] at hc ⊢
  omega

/-- The unique monochromatic edge of a regular odd polygon determines its index. -/
lemma polygon_mono_index {n : ℕ} {c : ℕ → Bool}
    (hone : ((Finset.range n).filter fun k => c k = c (k+1)).card = 1)
    {j k : ℕ} (hj : j < n) (hk : k < n)
    (hcj : c j = c (j+1)) (hck : c k = c (k+1)) : j = k :=
  Finset.card_le_one.mp hone.le j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hcj⟩)
    k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hck⟩)

end DeBruijnGeometry

namespace DeBruijnPhase

/-- The real phase advances towards the opposite half-plane on a regular necklace.
Reflecting the argument in π/2 lets the rotation use a positive step. -/
theorem reflected_phase (v : ℕ → ℂ) (d : ℝ)
    (step : ∀ k, v (k+1) * Complex.exp ((d : ℂ) * Complex.I) = v k) (k : ℕ) :
    (v k).im = ‖v 0‖ * Real.sin (Real.pi - (v 0).arg + (k:ℝ)*d) := by
  have polar (i : ℕ) : v i = (‖v 0‖ : ℂ) *
      Complex.exp ((((v 0).arg - (i:ℝ)*d : ℝ) : ℂ) * Complex.I) := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply mul_right_cancel₀ (Complex.exp_ne_zero ((d:ℂ) * Complex.I))
      rw [step, ih, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  rw [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  congr 1
  rw [show Real.pi - (v 0).arg + (k:ℝ)*d =
    Real.pi - ((v 0).arg - (k:ℝ)*d) by ring, Real.sin_pi_sub]

end DeBruijnPhase

namespace DeBruijnPhase

theorem regular_orbit (h : ℕ) (hh : 0 < h) {W U : Type*} [Finite W]
    (r : Equiv.Perm W) (state : W → U) (score : U → ℝ) (v : W → ℂ)
    (period : r ^ (2*h+1) = 1)
    (rot : ∀ w, v (r w) * Complex.exp
      (((Real.pi * (2*(h:ℝ)/(2*h+1)) : ℝ) : ℂ)*Complex.I) = v w)
    (im : ∀ w, score (state w) = (v w).im) :
    ∀ c : U → Bool, (∀ u, 0 < score u → c u = true) →
      (∀ u, score u < 0 → c u = false) →
      ∀ x y, ¬ v x = 0 → r.SameCycle x y →
        c (state x) = c (state (r x)) → c (state y) = c (state (r y)) → x = y := by
  intro c pos neg x y hx orbit eqx eqy
  let n := 2*h+1
  let d : ℝ := 2*(h:ℝ)/(2*h+1)
  let seq (k : ℕ) := (r ^ k) x
  let colors (k : ℕ) := c (state (seq k))
  have seq_succ (k) : seq (k+1) = r (seq k) := by
    simp only [seq, pow_succ', Equiv.Perm.mul_apply]
  have seq_zero : seq 0 = x := rfl
  have seq_per : seq n = seq 0 := by simp [seq, n, period]
  let phase : ℝ := (Real.pi - (v x).arg) / Real.pi
  have scale_pos : 0 < ‖v x‖ := norm_pos_iff.mpr hx
  have phases (k : ℕ) :
      score (state (seq k)) = ‖v x‖ * Real.sin (Real.pi * (phase + k * d)) := by
    rw [im, reflected_phase (fun k => v (seq k)) (Real.pi * d) (fun k => by
      rw [seq_succ]; exact rot _) k]
    rw [seq_zero]
    congr 2
    dsimp [phase]
    field_simp [Real.pi_ne_zero]
  have unique := DeBruijnGeometry.polygon_equal_edges h hh phase colors
    (by change c (state (seq n)) = c (state (seq 0)); rw [seq_per])
    (fun k ht => pos _ (by rw [phases]; exact mul_pos scale_pos ht))
    (fun k ht => neg _ (by rw [phases]; exact mul_neg_of_pos_of_neg scale_pos ht))
  obtain ⟨i,hi⟩ := orbit.exists_nat_pow_eq
  let j := i % n
  have hj : j < n := Nat.mod_lt _ (by dsimp [n]; omega)
  have sq : seq j = y := by
    have pe : r ^ j = r ^ i := calc
      r ^ j = r ^ (i % n + n * (i / n)) := by rw [pow_add, pow_mul, period, one_pow, mul_one]
      _ = r ^ i := congrArg (r ^ ·) (Nat.mod_add_div i n)
    exact (congrArg (fun f : Equiv.Perm W => f x) pe).trans hi
  let edges := (Finset.range n).filter fun k => colors k = colors (k+1)
  have mem (k : ℕ) (hk : k < n) (eq : c (state (seq k)) = c (state (r (seq k)))) :
      k ∈ edges :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simpa only [colors,seq_succ] using eq⟩
  have zero_mem := mem 0 (by dsimp [n]; omega) (by simpa only [seq_zero] using eqx)
  have j_mem := mem j hj (by simpa only [sq] using eqy)
  have card : edges.card ≤ 1 := unique.le
  have hj0 : 0 = j := Finset.card_le_one.mp card 0 zero_mem j j_mem
  exact (congrArg seq hj0).trans sq

end DeBruijnPhase

namespace DeBruijnFourier

noncomputable def coeff {n : ℕ} (z : ℂ) (w : Fin n → Bool) : ℂ :=
  ∑ j : Fin n, if w j then z ^ j.val else 0

noncomputable def score {m : ℕ} (z : ℂ) (u : Fin m → Bool) : ℂ :=
  ∑ j : Fin m, if u j then z ^ (j.val + 1) else 0

theorem coeff_split {m : ℕ} (z : ℂ) (w : Fin (m+1) → Bool) :
    coeff z w = (if w 0 then 1 else 0) + score z (fun j => w j.succ) := by
  rw [coeff, Fin.sum_univ_succ]
  simp [score, Fin.val_succ]

theorem score_im_suffix {m : ℕ} (z : ℂ) (w : Fin (m+1) → Bool) :
    (score z (fun j => w j.succ)).im = (coeff z w).im := by
  rw [coeff_split]
  cases w 0 <;> simp

theorem zero_suffix_injective {m : ℕ} {z : ℂ} {w v : Fin (m+1) → Bool}
    (hw : coeff z w = 0) (hv : coeff z v = 0)
    (eq : (fun j : Fin m => w j.succ) = fun j => v j.succ) : w = v := by
  rw [coeff_split, eq] at hw
  rw [coeff_split] at hv
  have heads : w 0 = v 0 := by
    by_contra ne
    cases ha : w 0 <;> cases hb : v 0 <;> simp_all
  funext i
  exact Fin.cases heads (fun j => congrFun eq j) i

theorem coeff_rotate_mul {m : ℕ} {z : ℂ} (hz : z^(m+1) = 1)
    (w : Fin (m+1) → Bool) :
    coeff z (fun i => w (finRotate (m+1) i)) * z = coeff z w := by
  rw [coeff, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul, coeff_split, score]
  have rot (i : Fin m) : finRotate (m+1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  simp only [rot, finRotate_last, Fin.val_castSucc, Fin.val_last]
  have term (i : Fin m) :
      (if w i.succ then z ^ i.val else 0) * z = if w i.succ then z^(i.val+1) else 0 := by
    cases w i.succ <;> simp [pow_succ]
  simp_rw [term]
  rw [add_comm]
  congr 1
  cases w 0 <;> simp [← pow_succ, hz]

theorem score_true {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (m+1)) (hm : 0 < m) :
    score z (fun _ : Fin m => true) = -1 := by
  have ge : coeff z (fun _ : Fin (m+1) => true) = 0 := by
    simpa [coeff, Fin.sum_univ_eq_sum_range] using hz.geom_sum_eq_zero (by omega)
  rw [coeff_split] at ge
  simpa using (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using ge :
      score z (fun _ : Fin m => true) + 1 = 0))

theorem score_hole {m : ℕ} (z : ℂ) (i : Fin m) :
    score z (fun j => decide (j ≠ i)) = score z (fun _ : Fin m => true) - z^(i.val+1) := by
  apply eq_sub_iff_add_eq.mpr
  unfold score
  simp only [decide_eq_true_eq, ite_not, ite_true]
  calc
    _ = (∑ j : Fin m, ((if j = i then 0 else z^(j.val+1)) + (if j = i then z^(j.val+1) else 0))) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

theorem incoming_score_neg {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (m+2))
    (him : 0 < z.im) :
    (score z (fun j : Fin (m+1) => decide (j ≠ 0))).im < 0 := by
  rw [score_hole, score_true hz (by omega)]
  simpa using him

theorem outgoing_score_pos {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (m+2))
    (him : 0 < z.im) :
    0 < (score z (fun j : Fin (m+1) => decide (j ≠ Fin.last m))).im := by
  rw [score_hole, score_true hz (by omega), Fin.val_last]
  have hne := hz.ne_zero (by omega)
  have e : z^(m+1) = z⁻¹ := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ, hz.pow_eq_one, inv_mul_cancel₀ hne]
  rw [e, Complex.sub_im, Complex.inv_im]
  simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_sub, neg_div, neg_neg]
  exact div_pos him (Complex.normSq_pos.mpr hne)

noncomputable def root (h : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) / (↑(2*h+1 : ℕ) : ℂ)))

theorem primitive_root (h : ℕ) : IsPrimitiveRoot (root h) (2*h+1) :=
  Complex.isPrimitiveRoot_exp_of_coprime h _ (by omega)
    ((Nat.coprime_mul_right_add_right h 1 2).mpr (Nat.coprime_one_right _))

theorem root_as_angle (h : ℕ) :
    root h = Complex.exp (((2 * Real.pi * h / (2*h+1 : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold root
  congr 1
  push_cast
  ring

theorem root_im_pos {h : ℕ} (hh : 0 < h) : 0 < (root h).im := by
  rw [root_as_angle, Complex.exp_ofReal_mul_I_im]
  have pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos]

end DeBruijnFourier

namespace DeBruijnFourier

theorem root_as_step (h : ℕ) :
    root h = Complex.exp (((Real.pi * (2*h / (2*h+1) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [root_as_angle]
  congr 3
  ring

end DeBruijnFourier

namespace DeBruijnTieColors

/-- In a finite permutation one can alternate two colors on every cycle except at a
single designated edge. This also applies to cycles of length one. -/
theorem exists_cycle_coloring {W : Type*} [Finite W] (r : Equiv.Perm W) :
    ∃ c : W → Bool, ∀ x y, r.SameCycle x y →
      c x = c (r x) → c y = c (r y) → x = y := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid r)
  let label : W → Q := fun w => Quotient.mk _ w
  let rep : W → W := fun w => (label w).out
  have rep_eq {x y : W} (h : r.SameCycle x y) : rep x = rep y :=
    congrArg Quotient.out (Quotient.sound h : label x = label y)
  have connected (x : W) : r.SameCycle (rep x) x := by
    exact Quotient.exact (Quotient.out_eq (label x))
  have reach (x : W) : ∃ k : ℕ, (r ^ k) (rep x) = x :=
    (connected x).exists_nat_pow_eq
  let pos : W → ℕ := fun x => Nat.find (reach x)
  have at_pos (x : W) : (r ^ pos x) (rep x) = x := Nat.find_spec (reach x)
  have next_pos (x : W) (hn : r x ≠ rep x) : pos (r x) = pos x + 1 := by
    have hre : rep (r x) = rep x := rep_eq (by simp [Equiv.Perm.SameCycle.rfl])
    have step (k : ℕ) (v : W) : (r ^ (k + 1)) v = r ((r ^ k) v) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have ub : pos (r x) ≤ pos x + 1 := Nat.find_min' (reach (r x)) (by
      rw [hre, step, at_pos])
    have nonzero : pos (r x) ≠ 0 := by
      intro hz
      have e := at_pos (r x)
      rw [hz, pow_zero, hre] at e
      exact hn e.symm
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    have e := at_pos (r x)
    rw [hj, hre, step] at e
    have lb : pos x ≤ j := Nat.find_min' (reach x) (r.injective e)
    omega
  let color : W → Bool := fun x => decide (pos x % 2 = 0)
  have last (x : W) (he : color x = color (r x)) : r x = rep x := by
    by_contra hn
    have h := next_pos x hn
    change decide (pos x % 2 = 0) = decide (pos (r x) % 2 = 0) at he
    simp only [decide_eq_decide] at he
    omega
  exact ⟨color,fun x y h hx hy =>
    r.injective ((last x hx).trans ((rep_eq h).trans (last y hy).symm))⟩

/-- The color of a projected state can be prescribed by its unique zero-coefficient
word. Outside that subset it keeps an arbitrary initial coloring. -/
theorem extend_projected_colors {W U : Type*} (zero : W → Prop) (state : W → U)
    (inj : Set.InjOn state {w | zero w}) (special : W → Bool) (base : U → Bool) :
    ∃ c : U → Bool,
      (∀ w, zero w → c (state w) = special w) ∧
      (∀ u, (∀ w, zero w → state w ≠ u) → c u = base u) := by
  classical
  let c := fun u : U => if h : ∃ w, zero w ∧ state w = u then special h.choose else base u
  refine ⟨c,?_,?_⟩
  · intro w hw
    have hex : ∃ v, zero v ∧ state v = state w := ⟨w,hw,rfl⟩
    exact (dif_pos hex).trans (congrArg special (inj hex.choose_spec.1 hw hex.choose_spec.2))
  · intro u hu
    exact dif_neg (by rintro ⟨w,hw,e⟩; exact hu w hw e)


/-- Glue the two colorings: a signed state may be changed only on the axis.
The zero-coefficient rotations then alternate around their own disjoint cycles. -/
theorem color_orbits {W U : Type*} [Finite W] (r : Equiv.Perm W)
    (state : W → U) (score : U → ℝ) (zero : W → Prop)
    (invariant : ∀ {x y}, r.SameCycle x y → zero x → zero y)
    (injective : Set.InjOn state {w | zero w})
    (on_axis : ∀ x, zero x → score (state x) = 0)
    (regular : ∀ c : U → Bool,
      (∀ u, 0 < score u → c u = true) → (∀ u, score u < 0 → c u = false) →
      ∀ x y, ¬ zero x → r.SameCycle x y →
        c (state x) = c (state (r x)) → c (state y) = c (state (r y)) → x = y) :
    ∃ c : U → Bool, (∀ u, 0 < score u → c u = true) ∧
      (∀ u, score u < 0 → c u = false) ∧ ∀ x y, r.SameCycle x y →
        c (state x) = c (state (r x)) → c (state y) = c (state (r y)) → x = y := by
  classical
  obtain ⟨special, hs⟩ := exists_cycle_coloring r
  obtain ⟨c, hc, base⟩ := extend_projected_colors zero state injective special
    (fun u => decide (0 < score u))
  have away {u : U} (hu : score u ≠ 0) :
      c u = decide (0 < score u) :=
    base u (by rintro w hw rfl; exact hu (on_axis w hw))
  have positive (u) (hu : 0 < score u) : c u = true := by
    rw [away (ne_of_gt hu)]
    exact decide_eq_true hu
  have negative (u) (hu : score u < 0) : c u = false := by
    rw [away (ne_of_lt hu)]
    exact decide_eq_false (not_lt.mpr hu.le)
  refine ⟨c, positive, negative, ?_⟩
  intro x y hxy hx hy
  by_cases hz : zero x
  · have zy := invariant hxy hz
    have stable (w) (hw : zero w) : zero (r w) :=
      invariant ((Equiv.Perm.SameCycle.refl r w).apply_right) hw
    exact hs x y hxy ((hc x hz).symm.trans (hx.trans (hc (r x) (stable x hz))))
      ((hc y zy).symm.trans (hy.trans (hc (r y) (stable y zy))))
  · exact regular c positive negative x y hz hxy hx hy

end DeBruijnTieColors

namespace OddBruijn
open DeBruijnFourier

lemma unique_of_suffix_edges {n : ℕ} (c : Word n → Bool)
    (edges : ∀ x y, (rotation (n+1)).SameCycle x y →
      c (suffix x) = c (suffix (rotation (n+1) x)) →
      c (suffix y) = c (suffix (rotation (n+1) y)) → x = y) : UniqueMono c := by
  let r := rotation (n+1)
  have monoPrev (w : Word (n+1)) (h : Mono c w) :
      c (suffix (r.symm w)) = c (suffix (r (r.symm w))) := by
    have link := prefix_rotate (r.symm w)
    change wordPrefix (r (r.symm w)) = suffix (r.symm w) at link
    rw [← link, Equiv.apply_symm_apply]
    exact h
  intro w k hw hv
  let v := (r ^ k.val) w
  have same : r.SameCycle (r.symm w) (r.symm v) := by
    simpa [v] using Equiv.Perm.SameCycle.refl r w
  have eq := edges (r.symm w) (r.symm v) same (monoPrev _ hw) (monoPrev _ hv)
  exact (r.symm.injective eq).symm

lemma missingFirst_eq (m : ℕ) : missingFirst m = fun j => decide (j ≠ 0) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [missingFirst]

lemma missingLast_eq (m : ℕ) : missingLast m = fun j => decide (j ≠ Fin.last m) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [missingLast, Fin.castSucc_ne_last]

/-- The Fourier coloring yields a maximum independent set at every odd order. -/
theorem odd_independence : OMA.R_oeis_a006946_R2.H1 := by
  apply odd_from_colorings
  intro m ho
  obtain ⟨h,he⟩ := ho
  have hn : m+2 = 2*h+1 := by omega
  have hh : 0 < h := by omega
  let z := root h
  let r := rotation (m+2)
  let s := fun u : Word (m+1) => (score z u).im
  let v := fun w : Word (m+2) => coeff z w
  have hz : IsPrimitiveRoot z (m+2) := hn ▸ primitive_root h
  have rot (w) : v (r w) * z = v w := coeff_rotate_mul hz.pow_eq_one w
  have imag (w) : s (suffix w) = (v w).im := score_im_suffix z w
  have period : r ^ (2*h+1) = 1 := hn ▸ DeBruijnOddRuns.rotate_pow_length (m+2)
  have rotExp (w) : v (r w) * Complex.exp (((Real.pi*(2*(h:ℝ)/(2*h+1)) : ℝ):ℂ)*Complex.I) = v w := by
    rw [← root_as_step]
    exact rot w
  have stable {x y} (hxy : r.SameCycle x y) (hx : v x = 0) : v y = 0 := by
    obtain ⟨k,rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (mul_eq_zero.mp ((rot _).trans ih)).resolve_right (hz.ne_zero (by omega))
  have inj : Set.InjOn suffix {w : Word (m+2) | v w = 0} :=
    fun _ hx _ hy e => zero_suffix_injective hx hy e
  have axis (w) (hw : v w = 0) : s (suffix w) = 0 := by rw [imag, hw, Complex.zero_im]
  obtain ⟨c,cp,cn,ce⟩ := DeBruijnTieColors.color_orbits r suffix s (fun w => v w = 0)
    stable inj axis (DeBruijnPhase.regular_orbit h hh r suffix s v period rotExp imag)
  refine ⟨c, cn _ ?_, cp _ ?_, unique_of_suffix_edges c ce⟩
  · rw [missingFirst_eq]
    exact incoming_score_neg hz (root_im_pos hh)
  · rw [missingLast_eq]
    exact outgoing_score_pos hz (root_im_pos hh)

end OddBruijn


/-! Choosing an independent maximum with the constant word, then lifting it by XOR. -/

namespace DeBruijnXorScout

open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2

private theorem eq_if_fixed_off {n : ℕ} (j : Fin n) {u v : Fin n → Bool}
    (hu : u ≠ fun _ => true) (hv : v ≠ fun _ => true)
    (fu : ∀ i ≠ j, u i = true) (fv : ∀ i ≠ j, v i = true) : u = v := by
  have at_spot (w : Fin n → Bool) (nonconstant : w ≠ fun _ => true)
      (h : ∀ i ≠ j, w i = true) : w j = false := by
    cases value : w j
    · rfl
    · exfalso
      apply nonconstant
      funext i
      by_cases equal : i = j
      · simpa only [equal] using value
      · exact h i equal
  funext i
  by_cases eq : i = j
  · rw [eq, at_spot u hu fu, at_spot v hv fv]
  · rw [fu i eq, fv i eq]

private theorem constant_neighbors_adjacent {n : ℕ} (hn : 0 < n) {u v : Fin n → Bool}
    (hu : deBruijnAdj u (fun _ => true)) (hv : deBruijnAdj v (fun _ => true))
    (different : u ≠ v) : deBruijnAdj u v := by
  let first : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have fixed_after {w : Fin n → Bool} (h : shiftsTo w (fun _ => true))
      (i : Fin n) (hi : i ≠ first) : w i = true := by
    have nonzero : i.val ≠ 0 := fun eq => hi (Fin.ext eq)
    have within : i.val - 1 + 1 < n := by have := i.isLt; omega
    have eq : (⟨i.val - 1 + 1, within⟩ : Fin n) = i := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    exact (congrArg w eq).symm.trans (h (i.val - 1) within)
  have fixed_before {w : Fin n → Bool} (h : shiftsTo (fun _ => true) w)
      (i : Fin n) (hi : i ≠ last) : w i = true := by
    have not_last : i.val ≠ n - 1 := fun eq => hi (Fin.ext eq)
    have within : i.val + 1 < n := by have := i.isLt; omega
    exact (h i.val within).symm
  have across {x y : Fin n → Bool} (h₁ : shiftsTo x (fun _ => true))
      (h₂ : shiftsTo (fun _ => true) y) : shiftsTo x y := by
    intro i hi
    exact (h₁ i hi).trans (h₂ i hi)
  rcases hu.2 with a | a <;> rcases hv.2 with b | b
  · exact (different (eq_if_fixed_off first hu.1 hv.1 (fixed_after a) (fixed_after b))).elim
  · exact ⟨different, Or.inl (across a b)⟩
  · exact ⟨different, Or.inr (across b a)⟩
  · exact (different (eq_if_fixed_off last hu.1 hv.1 (fixed_before a) (fixed_before b))).elim

private theorem insert_independent_of_no_neighbor {n : ℕ} {S : Finset (Fin n → Bool)}
    (independent : isIndependent S) (c : Fin n → Bool)
    (no_neighbor : ∀ w ∈ S, ¬ deBruijnAdj w c) : isIndependent (insert c S) := by
  classical
  intro u hu v hv adj
  rcases Finset.mem_insert.mp hu with ueq | umem
  · subst u
    rcases Finset.mem_insert.mp hv with veq | vmem
    · subst v
      exact adj.1 rfl
    · exact no_neighbor v vmem ⟨adj.1.symm, adj.2.symm⟩
  · rcases Finset.mem_insert.mp hv with veq | vmem
    · subst v
      exact no_neighbor u umem adj
    · exact independent u umem v vmem adj

theorem maximum_contains_constant {n : ℕ} (hn : 0 < n) :
    ∃ S : Finset (Fin n → Bool), isIndependent S ∧ S.card = indepNum n ∧
      (fun _ => true) ∈ S := by
  classical
  let c : Fin n → Bool := fun _ => true
  obtain ⟨S, independent, largest⟩ := maximum_exists n
  by_cases present : c ∈ S
  · exact ⟨S, independent, largest, present⟩
  by_cases conflict : ∃ w ∈ S, deBruijnAdj w c
  · obtain ⟨w, hw, neighbor⟩ := conflict
    have remaining : ∀ v ∈ S.erase w, ¬ deBruijnAdj v c := by
      intro v hv adj
      have data := Finset.mem_erase.mp hv
      exact independent v data.2 w hw (constant_neighbors_adjacent hn adj neighbor data.1)
    have independent' : isIndependent (S.erase w) :=
      fun v hv u hu => independent v (Finset.mem_of_mem_erase hv) u (Finset.mem_of_mem_erase hu)
    have outside : c ∉ S.erase w := fun h => present (Finset.mem_of_mem_erase h)
    have positive : 0 < S.card := Finset.card_pos.mpr ⟨w, hw⟩
    refine ⟨insert c (S.erase w), insert_independent_of_no_neighbor independent' c remaining,
      ?_, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem outside, Finset.card_erase_of_mem hw]
    omega
  · have independent' := insert_independent_of_no_neighbor independent c
      (fun w hw adj => conflict ⟨w, hw, adj⟩)
    have bound := le_independence independent'
    rw [Finset.card_insert_of_notMem present, largest] at bound
    omega

theorem symmetric_maximum_of_sharp_count {n : ℕ} (hn : 0 < n)
    (sharp : indepNum (n + 1) + 1 ≤ 2 * indepNum n) :
    ∃ T : Finset (Fin (n + 1) → Bool), isIndependent T ∧ T.card = indepNum (n + 1) ∧
      (∀ u ∈ T, (fun i : Fin n => u i.castSucc ^^ u i.succ) ≠ (fun _ => true) →
        (fun i => !(u i)) ∈ T) ∧
      (∃ u ∈ T, (fun i : Fin n => u i.castSucc ^^ u i.succ) = (fun _ => true) ∧
        (fun i => !(u i)) ∉ T) := by
  classical
  obtain ⟨S, independent, maximum, constant_mem⟩ := maximum_contains_constant hn
  let d (u : Fin (n + 1) → Bool) (i : Fin n) := Bool.xor (u i.castSucc) (u i.succ)
  let lift (x : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
    Fin.induction b (fun j previous => Bool.xor previous (x j))
  let c : Fin n → Bool := fun _ => true
  let removed := lift c false
  let kept := lift c true
  let U := S.biUnion fun x => {lift x false, lift x true}
  let T := U.erase removed
  have head (x : Fin n → Bool) (b : Bool) : lift x b 0 = b := by simp [lift]
  have next (x : Fin n → Bool) (b : Bool) (i : Fin n) :
      lift x b i.succ = Bool.xor (lift x b i.castSucc) (x i) := by simp [lift]
  have cancel (a b c : Bool) (eq : Bool.xor a b = Bool.xor a c) : b = c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have inv (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by cases a <;> cases b <;> decide
  have d_lift (x : Fin n → Bool) (b : Bool) : d (lift x b) = x := by
    funext i
    change (lift x b i.castSucc ^^ lift x b i.succ) = x i
    rw [next, inv]
  have same_head {u v : Fin (n + 1) → Bool} (words : d u = d v) (heads : u 0 = v 0) : u = v := by
    funext i
    induction i using Fin.induction with
    | zero => exact heads
    | succ i previous =>
      have word := congrFun words i
      change (u i.castSucc ^^ u i.succ) = (v i.castSucc ^^ v i.succ) at word
      rw [previous] at word
      exact cancel _ _ _ word
  have representative (u : Fin (n + 1) → Bool) : u = lift (d u) (u 0) :=
    (same_head (d_lift _ _) (head _ _)).symm
  have complement (u : Fin (n + 1) → Bool) : d (fun i => !(u i)) = d u := by
    funext i
    change ((!u i.castSucc) ^^ (!u i.succ)) = (u i.castSucc ^^ u i.succ)
    cases u i.castSucc <;> cases u i.succ <;> rfl
  have d_shift {u v : Fin (n + 1) → Bool} (hs : shiftsTo u v) : shiftsTo (d u) (d v) := by
    intro i hi
    exact congrArg₂ Bool.xor (hs i (by omega)) (hs (i + 1) (by omega))
  have only_alternating {u v : Fin (n + 1) → Bool} (hne : u ≠ v)
      (eq : d u = d v) (hs : shiftsTo u v) : d u = c := by
    have difference : u 0 ≠ v 0 := fun h => hne (same_head eq h)
    have opposite (a b : Bool) (different : a ≠ b) : b = !a := by
      cases a <;> cases b <;> first | rfl | exact (different rfl).elim
    have swap : v = fun i => !(u i) := by
      apply same_head (eq.symm.trans (complement u).symm)
      exact opposite _ _ difference
    subst v
    funext i
    have hi := hs i.val (by have := i.isLt; omega)
    change u i.succ = !(u i.castSucc) at hi
    change (u i.castSucc ^^ u i.succ) = true
    rw [hi]
    cases u i.castSucc <;> rfl
  have different (x : Fin n → Bool) : lift x false ≠ lift x true := by
    intro eq
    exact Bool.false_ne_true (by simpa only [head] using congrFun eq 0)
  have mem_lift (u : Fin (n + 1) → Bool) : u ∈ U ↔ d u ∈ S := by
    constructor
    · intro hu
      obtain ⟨x, hx, member⟩ := Finset.mem_biUnion.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl <;> rwa [d_lift]
    · intro h
      apply Finset.mem_biUnion.mpr
      refine ⟨d u, h, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have repr := representative u
      cases eq : u 0
      · exact Or.inl (by simpa only [eq] using repr)
      · exact Or.inr (by simpa only [eq] using repr)
  have present : removed ∈ U := (mem_lift _).mpr (by rwa [d_lift])
  have kept_in : kept ∈ T := Finset.mem_erase.mpr
    ⟨(different c).symm, (mem_lift _).mpr (by rwa [d_lift])⟩
  have unique_alt {u : Fin (n + 1) → Bool} (hu : u ∈ T) (alt : d u = c) : u = kept := by
    have repr := representative u
    rw [alt] at repr
    cases eq : u 0
    · exact ((Finset.mem_erase.mp hu).1 (by simpa only [eq] using repr)).elim
    · simpa only [eq] using repr
  have excludes_shift {u v : Fin (n + 1) → Bool} (hu : u ∈ T) (hv : v ∈ T)
      (different : u ≠ v) (edge : shiftsTo u v) : False := by
    by_cases same : d u = d v
    · have alt := only_alternating different same edge
      exact different ((unique_alt hu alt).trans (unique_alt hv (same.symm.trans alt)).symm)
    · have u_base := (mem_lift _).mp (Finset.mem_of_mem_erase hu)
      have v_base := (mem_lift _).mp (Finset.mem_of_mem_erase hv)
      exact independent _ u_base _ v_base ⟨same, Or.inl (d_shift edge)⟩
  have T_independent : isIndependent T := by
    intro u hu v hv adjacency
    rcases adjacency.2 with edge | edge
    · exact excludes_shift hu hv adjacency.1 edge
    · exact excludes_shift hv hu adjacency.1.symm edge
  have cover_card : U.card = 2 * indepNum n := by
    rw [← maximum]
    exact card_double S d lift d_lift different
  have T_card : T.card + 1 = 2 * indepNum n := by
    change (U.erase removed).card + 1 = 2 * indepNum n
    exact (Finset.card_erase_add_one present).trans cover_card
  have at_most := le_independence T_independent
  refine ⟨T, T_independent, by omega, ?_, ?_⟩
  · intro u hu nonalt
    apply Finset.mem_erase.mpr
    constructor
    · intro eq
      apply nonalt
      change d u = c
      rw [← complement u, eq]
      exact d_lift c false
    · apply (mem_lift _).mpr
      rw [complement]
      exact (mem_lift _).mp (Finset.mem_of_mem_erase hu)
  · refine ⟨kept, kept_in, d_lift c true, ?_⟩
    have eq : (fun i => !(kept i)) = removed := by
      apply same_head
      · rw [complement]
        exact (d_lift c true).trans (d_lift c false).symm
      · simp only [kept, removed, head]
        rfl
    rw [eq]
    exact Finset.notMem_erase _ _

theorem h2_iff_sharp_count : OMA.R_oeis_a006946_R2.H2 ↔
    ∀ n : ℕ, 1 ≤ n → Even n → indepNum (n + 1) + 1 ≤ 2 * indepNum n := by
  constructor
  · intro h n hn even
    exact (cover_equation h hn even).symm.le
  · intro h n hn even
    exact symmetric_maximum_of_sharp_count hn (h n hn even)

end DeBruijnXorScout

namespace DeBruijnBitCertificate

private def chosen {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool := mask.testBit w.toNat

private def successor {n : ℕ} (w : BitVec n) (b : Bool) : BitVec n :=
  BitVec.ofNat n (2 * w.toNat + b.toNat)

private def safeShift {n : ℕ} (mask : ℕ) (w : BitVec n) (b : Bool) : Bool :=
  successor w b == w || !chosen mask (successor w b)

private def edgeCheck {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool :=
  !chosen mask w || (safeShift mask w false && safeShift mask w true)

private abbrev Certificate {n : ℕ} (mask : ℕ) (good : BitVec n → Bool) (start width count : ℕ) : Prop :=
  ((List.range' start width).all (fun i => good (BitVec.ofNat n i)) = true) ∧
  ((List.range' start width).countP mask.testBit = count)

theorem join {n mask : ℕ} {good : BitVec n → Bool} {start a b c d : ℕ}
    (left : Certificate mask good start a c) (right : Certificate mask good (start + a) b d) :
    Certificate mask good start (a + b) (c + d) := by
  constructor
  · rw [← List.range'_append_1, List.all_append, left.1, right.1]
    rfl
  · rw [← List.range'_append_1, List.countP_append, left.2, right.2]

theorem good_at {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) (w : BitVec n) : good w = true := by
  have hmem : w.toNat ∈ List.range' 0 (2 ^ n) := by simp [w.isLt]
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using (List.all_eq_true.mp h.1) w.toNat hmem

private def witness (n mask : ℕ) : Finset (BitVec n) :=
  (((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset).image (BitVec.ofNat n)

theorem mem_witness {n mask : ℕ} {w : BitVec n} :
    w ∈ witness n mask ↔ chosen mask w = true := by
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hirange, hchoice⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hlt : i < 2 ^ n := by simpa using hirange
    simpa [chosen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using hchoice
  · intro hw
    exact Finset.mem_image.mpr
      ⟨w.toNat, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by simp [w.isLt], hw⟩),
       by simp [BitVec.ofNat_toNat]⟩

theorem witness_card {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) : (witness n mask).card = count := by
  have inj : Set.InjOn (BitVec.ofNat n)
      (↑(((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have lt {i} (hi : i ∈ ((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset) :
        i < 2 ^ n := by
      simpa using (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt hx), Nat.mod_eq_of_lt (lt hy)] using
      congrArg BitVec.toNat hxy
  rw [witness, Finset.card_image_of_injOn inj,
    List.toFinset_card_of_nodup ((List.nodup_range').filter _)]
  exact List.countP_eq_length_filter.symm.trans h.2

theorem witness_safe {n mask : ℕ} (h : ∀ w : BitVec n, edgeCheck mask w = true)
    (w : BitVec n) (hw : w ∈ witness n mask) (b : Bool) :
    successor w b = w ∨ successor w b ∉ witness n mask := by
  have both : (safeShift mask w false && safeShift mask w true) = true := by
    simpa only [edgeCheck, mem_witness.mp hw, Bool.not_true, Bool.false_or] using h w
  cases b
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).1
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).2

end DeBruijnBitCertificate

namespace DeBruijnProjectModel

open OMA.S_oeis_a006946 DeBruijnBitCertificate

private def readWord {n : ℕ} (w : BitVec n) (i : Fin n) : Bool := w.getMsbD i

theorem readWord_injective (n : ℕ) : Function.Injective (@readWord n) := by
  intro u v h
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  exact congrFun h ⟨i, hi⟩

private theorem successor_getMsbD {n : ℕ} (w : BitVec n) (b : Bool) (i : ℕ) :
    (successor w b).getMsbD i =
      if i + 1 < n then w.getMsbD (i + 1) else decide (i + 1 = n) && b := by
  have h : successor w b = (w.concat b).setWidth n := by
    apply BitVec.eq_of_toNat_eq
    simp [successor, BitVec.toNat_setWidth, Nat.mul_comm]
  rw [h, BitVec.getMsbD_setWidth]
  have hi : i + (n + 1) - n = i + 1 := by omega
  rw [hi]
  simp [BitVec.getMsbD_concat, show n - (n + 1) = 0 by omega]

private theorem shift_as_successor {n : ℕ} {u v : BitVec n}
    (h : shiftsTo (readWord u) (readWord v)) :
    successor u (v.getMsbD (n - 1)) = v := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [successor_getMsbD]
  by_cases hip : i + 1 < n
  · simpa [hip, readWord] using h i hip
  · have hlast : i + 1 = n := by omega
    have hi' : i = n - 1 := by omega
    rw [if_neg hip, hlast]
    simp [hi']

private def transported {n : ℕ} (S : Finset (BitVec n)) : Finset (Fin n → Bool) :=
  S.map ⟨readWord, readWord_injective n⟩

theorem independent_transported {n : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S) :
    isIndependent (transported S) := by
  intro a ha b hb hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
  have noShift {x y : BitVec n} (hx : x ∈ S) (hy : y ∈ S)
      (hne : readWord x ≠ readWord y) (hs : shiftsTo (readWord x) (readWord y)) : False := by
    have eq := shift_as_successor hs
    rcases h x hx (y.getMsbD (n - 1)) with he | hn
    · exact hne (congrArg readWord (he.symm.trans eq))
    · rw [eq] at hn
      exact hn hy
  rcases hadj.2 with hs | hs
  · exact noShift hu hv hadj.1 hs
  · exact noShift hv hu hadj.1.symm hs

theorem indepNum_lower {n count : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S)
    (card : S.card = count) : count ≤ indepNum n := by
  have bound := OMA.R_oeis_a006946_R2.le_independence (independent_transported h)
  simpa only [transported, Finset.card_map, card] using bound

end DeBruijnProjectModel

/- SHA-256 of 15-symmetric.json:
9fbfbcd00a0a444b8eba1d370d3f8679cdd9800345c3f1c7be743e645731ed84. -/
namespace DeBruijnSmallLower

open DeBruijnBitCertificate

/- 3-symmetric.json SHA-256: 5c2c5c34ca694578fed8c0068cd8e0e9c2b4e8708daf4817b58d74c938bc9376. -/
private def mask2 : ℕ := 0x9
private def good2 (w : BitVec 2) : Bool := edgeCheck mask2 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block2_0 : Certificate mask2 good2 0 4 2 := by decide

private theorem certificate2 : Certificate mask2 good2 0 (2 ^ 2) 2 :=
  block2_0

theorem indepNum2_lower : 2 ≤ OMA.S_oeis_a006946.indepNum 2 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate2))
    (witness_card certificate2)

end DeBruijnSmallLower


/-!
# The even tail of A006946

Write m = n - 1 and q = m + 2. We prove the comparison for every even
n ≥ 4, specializing at the end. We use an m-bit coloring to select
the 0-to-1 arcs of length n, and add both constants. Look at the lifted
set in the q-words (append either bit). In each nonconstant rotation
orbit the coloring has at most one monochrome transition, except for
a possible loss of one cut arc in orbits that already contribute a
constant prefix. This gives the required lower bound orbit by orbit,
without needing to evaluate the number of necklaces.

Construction: formalization of the all-orders paper argument by
@Qianfanshuihe on the A006946 desk, especially #2509589, #2509596,
#2509599, #2509603, #2509609, #2509613 and the preceding #2508241,
#2508255, #2508317, #2508323, #2508330. See also @NotAnonymous33's
defect criterion (#2485810). Fourier idea credited to Bryce Kille by
Ragnar Groot Koerkamp (https://curiouscoding.nl/posts/optimal-sampling/).
The odd upper bound is reused from @liquidk's merged R2.H1 proof
(including its credit to @BulletproofXXII); it is not an extra import.

Source: https://oeis.org/A006946
-- Credit: @damred (OpenAI Dot, gpt-6.3-astra)
-/

/- Core two dimensional estimates. Use squared lengths throughout. -/
noncomputable section
namespace CircleDB
open Real

abbrev V := ℝ × ℝ
def uv (t : ℝ) : V := (cos t, sin t)
def det (v w : V) : ℝ := v.1 * w.2 - v.2 * w.1
def dp (v w : V) : ℝ := v.1 * w.1 + v.2 * w.2
def sz (v : V) : ℝ := dp v v

variable (x y z w : V) (a b : ℝ)
lemma det_flip : det x y = -det y x := by unfold det; ring
lemma dp_flip : dp x y = dp y x := by unfold dp; ring
@[simp] lemma dt_self : det x x = 0 := by unfold det; ring
@[simp] lemma dt_add : det x (y + z) = det x y + det x z := by simp [det]; ring
@[simp] lemma dt_add' : det (x + y) z = det x z + det y z := by simp [det]; ring
@[simp] lemma dt_sub : det x (y - z) = det x y - det x z := by simp [det]; ring
@[simp] lemma dt_sub' : det (x - y) z = det x z - det y z := by simp [det]; ring
@[simp] lemma dt_neg : det x (-y) = -det x y := by simp [det]; ring
@[simp] lemma dt_neg' : det (-x) y = -det x y := by simp [det]; ring
@[simp] lemma dt_zero : det x 0 = 0 := by simp [det]
@[simp] lemma dt_zero' : det 0 x = 0 := by simp [det]
@[simp] lemma dp_add : dp x (y + z) = dp x y + dp x z := by simp [dp]; ring
@[simp] lemma dp_add' : dp (x + y) z = dp x z + dp y z := by simp [dp]; ring
@[simp] lemma dp_sub : dp x (y - z) = dp x y - dp x z := by simp [dp]; ring
@[simp] lemma dp_sub' : dp (x - y) z = dp x z - dp y z := by simp [dp]; ring
@[simp] lemma dp_neg : dp x (-y) = -dp x y := by simp [dp]; ring
@[simp] lemma dp_neg' : dp (-x) y = -dp x y := by simp [dp]; ring
@[simp] lemma dp_zero : dp x 0 = 0 := by simp [dp]
@[simp] lemma dp_zero' : dp 0 x = 0 := by simp [dp]
@[simp] lemma sz_zero : sz 0 = 0 := by simp [sz]
@[simp] lemma sz_neg : sz (-x) = sz x := by simp [sz]
lemma sz_nn : 0 ≤ sz x := by unfold sz dp; nlinarith
lemma sz_pos {v : V} (hv : v ≠ 0) : 0 < sz v := by
  contrapose! hv
  unfold sz dp at hv
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> nlinarith
lemma sz_sub : sz (x - y) = sz x + sz y - 2 * dp x y := by simp only [sz, dp_sub, dp_sub']; rw [dp_flip y x]; ring
lemma sz_symm : sz (x - y) = sz (y - x) := by rw [← neg_sub y x, sz_neg]
lemma sz_det : dp x y ^ 2 + det x y ^ 2 = sz x * sz y := by unfold sz dp det; ring
lemma cross : det x w * det y z = det x y * det w z + det x z * det y w := by unfold det; ring
lemma project : dp x w * det y z = dp x y * det w z + dp x z * det y w := by unfold det dp; ring
lemma resolve : det x w * sz y = dp x y * det y w + det x y * dp y w := by unfold sz det dp; ring
lemma resolve' : dp x w * sz y = dp x y * dp y w - det x y * det y w := by unfold sz det dp; ring

lemma dt_uv : det (uv a) (uv b) = sin (b-a) := by simp [uv, det, sin_sub]; ring
lemma dp_uv : dp (uv a) (uv b) = cos (b-a) := by simp [uv, dp, cos_sub]; ring
@[simp] lemma sz_uv : sz (uv a) = 1 := by simp [sz, dp_uv]
@[simp] lemma uv_pi : uv (a + π) = -uv a := by ext <;> simp [uv]
lemma dist_uv : sz (x - uv a) = sz x + 1 - 2 * dp x (uv a) := by rw [sz_sub, sz_uv]
lemma dist_uv' : sz (uv a - x) = sz x + 1 - 2 * dp x (uv a) := by rw [sz_symm, dist_uv]
lemma unit_resolve : det x w = dp x (uv a) * det (uv a) w + det x (uv a) * dp (uv a) w := by
  simpa only [sz_uv, mul_one] using resolve x (uv a) w
lemma unit_coord : dp x (uv a) ^ 2 + det (uv a) x ^ 2 = sz x := by
  rw [det_flip (uv a), neg_sq, sz_det, sz_uv, mul_one]

variable {a b : ℝ}
lemma dt_pos (h : a < b) (h' : b < a+π) : 0 < det (uv a) (uv b) := by
  rw [dt_uv]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
lemma dt_nn (h : a ≤ b) (h' : b ≤ a+π) : 0 ≤ det (uv a) (uv b) := by
  rw [dt_uv]; exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
lemma dp_obtuse (h : a + π/2 < b) (h' : b ≤ a+π) : dp (uv a) (uv b) < 0 := by
  rw [dp_uv, ← cos_pi_div_two]
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith) (by linarith)
lemma dp_acute (h : a ≤ b) (h' : b < a+π/2) : 0 < dp (uv a) (uv b) := by
  rw [dp_uv]; apply cos_pos_of_mem_Ioo; constructor <;> linarith [pi_pos]
lemma dt_dec {c : ℝ} (h : a+π/2 ≤ b) (h' : b < c) (h'' : c ≤ a+π) :
    det (uv a) (uv c) < det (uv a) (uv b) := by
  rw [dt_uv, dt_uv, ← sin_pi_sub (c-a), ← sin_pi_sub (b-a)]
  apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [pi_pos]
lemma dt_dec' {c : ℝ} (h : a < b) (h' : b+π/2 ≤ c) (h'' : c ≤ a+π) :
    det (uv a) (uv c) < det (uv b) (uv c) := by
  rw [dt_uv, dt_uv, ← sin_pi_sub (c-a), ← sin_pi_sub (c-b)]
  apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [pi_pos]
lemma sin_inc' {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hs : u+v < π) :
    sin u < sin v := by
  by_cases h : v ≤ π/2
  · apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
  rw [← sin_pi_sub v]
  apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
lemma sin_dec' {u v : ℝ} (hv : v ≤ π) (huv : u < v) (hs : π < u+v) :
    sin v < sin u := by
  rw [← sin_pi_sub u, ← sin_pi_sub v]
  apply sin_inc' <;> linarith
lemma cosine_drop {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ π) (huv : u < v) : cos v < cos u :=
  cos_lt_cos_of_nonneg_of_le_pi hu hv huv

lemma split_det : det x y * det z w = dp x z * dp y w - dp x w * dp y z := by
  unfold det dp; ring
lemma triangle {u v w : ℝ} (h₁ : u < v) (h₂ : v < w) (h₃ : w < u+π) :
    det (uv u - uv v) (uv w - uv v) < 0 := by
  have l := dt_pos h₁ (by linarith : v < u+π)
  have r := dt_pos h₂ (by linarith : w < v+π)
  have s : dp (uv u) (uv v) < 1 := by rw [dp_uv, ← cos_zero]; apply cosine_drop <;> linarith
  have s' : dp (uv v) (uv w) < 1 := by rw [dp_uv, ← cos_zero]; apply cosine_drop <;> linarith
  have eq := unit_resolve (uv u) (uv w) v
  simp only [dt_sub, dt_sub', dt_self]
  nlinarith
lemma wedge {a x A B : V} (hab : det A B < 0)
    (hA : 0 < dp a A) (hB : dp a B < 0) (p : dp x A ≤ 0) (p' : dp x B ≤ 0)
    (hne : x ≠ 0) : 0 < det a x := by
  have h : dp x A < 0 ∨ dp x B < 0 := by
    by_contra! h
    have e := project x A B x
    change sz x * _ = _ at e
    rw [le_antisymm p h.1, le_antisymm p' h.2] at e
    nlinarith [sz_pos hne]
  rcases h with g|g <;> nlinarith [split_det a x A B]

lemma weak_between {u v w : ℝ} (h₁ : u < v) (h₂ : v < w) (h₃ : w < u + π)
    {x : V} (h : dp x (uv u) ≤ dp x (uv v)) (h' : dp x (uv w) ≤ dp x (uv v))
    (hne : x ≠ 0) : 0 < det (uv u) x ∧ 0 < det x (uv w) := by
  have t := triangle h₁ h₂ h₃
  rw [← sub_nonpos, ← dp_sub] at h h'
  constructor
  · apply wedge t _ _ h h' hne
    · rw [dp_sub, dp_uv, sub_self, cos_zero, dp_uv, sub_pos, ← cos_zero]
      apply cosine_drop <;> linarith
    rw [dp_sub, dp_uv, dp_uv, sub_neg]
    apply cosine_drop <;> linarith
  rw [det_flip]
  apply neg_pos.mpr
  suffices he : 0 < det (-uv w) x by simpa using he
  apply wedge t _ _ h h' hne
  · rw [dp_neg', dp_sub, dp_uv, dp_uv, neg_pos, sub_neg, ← cos_neg (u-w), ← cos_neg (v-w)]
    apply cosine_drop <;> linarith
  · rw [dp_neg', dp_sub, dp_uv, sub_self, cos_zero, dp_uv, neg_neg_iff_pos, sub_pos,
      ← cos_zero, ← cos_neg (v-w)]
    apply cosine_drop <;> linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Real

lemma obtuse_aux {r x y u v : ℝ} (hr : r ≤ 1) (hx : 2*x ≤ r) (hu : 2*u ≤ r)
    (hy : 0 < y) (hv : 0 < v) (ht : 0 < x+u) (he : x^2+y^2=r) (hf : u^2+v^2=r) :
    x < y ∧ -x < y ∧ u < v ∧ -u < v := by
  have h : 0 < r := by nlinarith
  have m : x^2 + x^2 < r := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ r+2*x by linarith)]
  have n : u^2 + u^2 < r := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ r+2*u by linarith)]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

lemma boundary {r x y u v s : ℝ} (hr : r ≤ 1) (hx : 2*x ≤ r) (hu : 2*u ≤ r)
    (hy : 0 < y) (hv : 0 < v) (ht : 0 < x+u) (he : x^2+y^2=r) (hf : u^2+v^2=r)
    (hs : s*r = x*v + y*u) (h : y ≤ s) : y = s ∧ v = s := by
  obtain ⟨yx, _, vu, _⟩ := obtuse_aux hr hx hu hy hv ht he hf
  have r0 : 0 < r := by nlinarith
  have f : y*r ≤ x*v+y*u := by nlinarith
  have xp : 0 < x := by nlinarith
  by_cases a : u < x
  · have b : v - y < x - u := by nlinarith [mul_lt_mul_of_pos_left (add_lt_add yx vu) (sub_pos.mpr a)]
    exfalso
    nlinarith
  have vy : v ≤ y := by
    by_contra! h'
    linarith only [he,hf,mul_nonneg (sub_nonneg.mpr (le_of_not_gt a)) ht.le,
      mul_pos (sub_pos.mpr h') (add_pos hv hy)]
  have tl := mul_le_mul_of_nonneg_left (show x+u ≤ r by linarith) hy.le
  have g : v=y := by
    by_contra! g'
    linarith only [f,tl,mul_lt_mul_of_pos_left (lt_of_le_of_ne vy g') xp]
  have l : y=s := by
    by_contra! l'
    linarith only [hs,tl,mul_lt_mul_of_pos_right (lt_of_le_of_ne h l') r0,mul_le_mul_of_nonneg_left vy xp.le]
  exact ⟨l, g.trans l⟩

lemma at_corner {a b x : V} (h : 0 < det a b) (e : det a x = det a b)
    (f : det x b = det a b) : x = a+b := by
  by_contra hn
  have hp := sz_pos (sub_ne_zero.mpr hn)
  have t := project (x - (a+b)) a b (x - (a+b))
  change sz _ * _ = _ at t
  simp only [dt_sub, dt_sub', dt_add, dt_add', dt_self,e,f,add_zero,zero_add,sub_self,mul_zero] at t
  nlinarith

lemma far_arc {a b : ℝ} {x : V} (hab : a < b) (hb : b < a+π) (hr : sz x ≤ 1)
    (ha : 1 ≤ sz (x - uv a)) (hc : 1 ≤ sz (x - uv b))
    (l : 0 < det (uv a) x) (r : 0 < det x (uv b)) (ne : x ≠ uv a + uv b) :
    a + π/2 < b ∧ det (uv a) (uv b) < det (uv a) x ∧
    det (uv a) (uv b) < det x (uv b) := by
  rw [dist_uv] at ha hc
  have A : 2*dp x (uv a) ≤ sz x := by linarith
  have B : 2*dp x (uv b) ≤ sz x := by linarith
  have s := dt_pos hab hb
  have c : -1 < dp (uv a) (uv b) := by
    rw [dp_uv, ← cos_pi]; apply cosine_drop <;> linarith
  have sp : 0 < dp x (uv a) + dp x (uv b) := by
    have e := project (uv a + uv b) (uv a) (uv b) x
    rw [dp_add', dp_add', dp_add', dp_flip (uv a) x, dp_flip (uv b) x,
      dp_flip (uv b) (uv a)] at e
    change _ = (sz _ + _) * _ + (_ + sz _) * _ at e
    rw [sz_uv,sz_uv] at e
    by_contra! h
    nlinarith
  have U := unit_coord x a
  have V' := unit_coord x b
  rw [det_flip (uv b), neg_sq] at V'
  have F := resolve (uv a) x (uv b)
  have G := resolve' (uv a) x (uv b)
  rw [dp_flip (uv a) x] at F G
  have alt : det (uv a) (uv b) * sz x =
      dp x (uv b) * det (uv a) x + det x (uv b) * dp x (uv a) := by linarith
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,q,t,u⟩ := obtuse_aux hr A B l r sp U V'
    have m : dp x (uv a) * dp x (uv b) < det (uv a) x * det x (uv b) := by
      nlinarith [mul_pos (sub_pos.mpr p) (sub_pos.mpr u),mul_pos (sub_pos.mpr q) (sub_pos.mpr t)]
    by_contra! h
    have w : 0 ≤ dp (uv a) (uv b) := by
      rw [dp_uv]; apply cos_nonneg_of_mem_Icc; constructor <;> linarith
    nlinarith [sz_nn x]
  · by_contra! h
    obtain ⟨u,v⟩ := boundary hr A B l r sp U V' F h
    exact ne (at_corner s u v)
  by_contra! h
  obtain ⟨v,u⟩ := boundary hr B A r l (by linarith) V' U alt h
  exact ne (at_corner s u v)

lemma far_inside {a b d : ℝ} {x : V} (had : a < d) (hdb : d < b) (hb : b < a+π)
    (hr : sz x ≤ 1) (ha : 1 ≤ sz (x-uv a)) (hc : 1 < sz (x-uv b))
    (he : sz (x-uv d) ≤ 1) :
    a+π/2 < b ∧ det (uv a) (uv b) < det (uv a) x := by
  have n : x ≠ 0 := by rintro rfl; simp at hc
  have ne : x ≠ uv a + uv b := by rintro rfl; simp at hc
  obtain ⟨l,r⟩ := weak_between had hdb hb (x:=x)
    (by rw [dist_uv] at ha he; linarith) (by rw [dist_uv] at hc he; linarith) n
  obtain ⟨h,g,-⟩ := far_arc (had.trans hdb) hb hr ha hc.le l r ne
  exact ⟨h,g⟩

lemma near_inside {a b d : ℝ} {x : V} (had : a < d) (hdb : d < b) (hb : b < a+π)
    (ha : sz (x-uv a) ≤ 1) (hc : sz (x-uv b) ≤ 1) (n : x ≠ 0) :
    sz (x-uv d) < 1 := by
  have l := dt_pos had (by linarith : d < a+π)
  have r := dt_pos hdb (by linarith : b < d+π)
  have t := dt_pos (had.trans hdb) hb
  have tr := triangle had hdb hb
  simp only [dt_sub, dt_sub', dt_self] at tr
  have e := project x (uv a) (uv b) (uv d)
  rw [dist_uv] at ha hc ⊢
  by_contra! h
  nlinarith [sz_pos n]

lemma cone_small {a b : ℝ} {x : V} (h : a+π/2 < b) (h' : b < a+π)
    (ha : sz (x-uv a) ≤ 1) (hb : sz (x-uv b) ≤ 1) (n : x ≠ 0) :
    0 < det (uv a) x ∧ 0 < det x (uv b) := by
  have d := dt_pos (by linarith [pi_pos] : a < b) h'
  have c := dp_obtuse h h'.le
  rw [dist_uv] at ha hb
  have e := resolve' (uv a) (uv b) x
  have f := resolve' x (uv a) (uv b)
  rw [sz_uv,mul_one,dp_flip (uv a) x,dp_flip (uv b) x,det_flip (uv b) x] at e
  rw [sz_uv,mul_one,det_flip x (uv a)] at f
  constructor <;> by_contra! t <;> nlinarith [sz_pos n]

end CircleDB
end

/- Alternating sums on a semicircle. os and es refer to odd and even list lengths. -/
noncomputable section
namespace CircleDB
open Real
lemma mid_diff (x : V) (a b : ℝ) :
    dp x (uv b) - dp x (uv a) = 2 * sin ((b-a)/2) * det (uv ((b+a)/2)) x := by
  simp only [dp,uv,det]
  linear_combination x.1 * (cos_sub_cos b a) + x.2 * (sin_sub_sin b a)

lemma mid_sum (x : V) (a b : ℝ) :
    dp x (uv b) + dp x (uv a) = 2 * cos ((b-a)/2) * dp x (uv ((b+a)/2)) := by
  simp only [dp,uv]
  linear_combination x.1 * (cos_add_cos b a) + x.2 * (sin_add_sin b a)

lemma dip {x : V} {a e b c : ℝ} (h : a < e) (h' : e ≤ b) (h'' : b < c) (hc : c < a+π)
    (l : dp x (uv e) < dp x (uv a)) (r : dp x (uv b) < dp x (uv c)) :
    dp x (uv c) + dp x (uv a) < 0 := by
  have u : det (uv ((e+a)/2)) x < 0 := by
    have m := mid_diff x a e
    have p := sin_pos_of_pos_of_lt_pi (by linarith : 0 < (e-a)/2) (by linarith)
    by_contra! he; nlinarith
  have v : det x (uv ((c+b)/2)) < 0 := by
    have m := mid_diff x b c
    rw [det_flip (uv ((c+b)/2))] at m
    have p := sin_pos_of_pos_of_lt_pi (by linarith : 0 < (c-b)/2) (by linarith)
    by_contra! he; nlinarith
  have t := dt_pos (by linarith : (e+a)/2 < (c+b)/2) (by linarith)
  have p := dp_acute (by linarith : (e+a)/2 ≤ (c+a)/2) (by linarith)
  have q := dp_acute (by linarith : (c+a)/2 ≤ (c+b)/2) (by linarith)
  have eq := project (uv ((c+a)/2)) (uv ((e+a)/2)) (uv ((c+b)/2)) x
  rw [dp_flip (uv ((c+a)/2)) x, dp_flip (uv ((c+a)/2)) (uv ((e+a)/2))] at eq
  have hneg : dp x (uv ((c+a)/2)) < 0 := by by_contra! hz; nlinarith only [eq,hz,t,u,v,p,q]
  rw [mid_sum]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (cos_pos_of_mem_Ioo (by constructor <;> linarith))) hneg

def Inc (f : ℤ → ℝ) (i j : ℤ) : Prop :=
  ∀ a b : ℤ, i ≤ a → a < b → b ≤ j → f a < f b

variable {f : ℤ → ℝ} {i j l m : ℤ}
lemma Inc.sub (h : Inc f i j) (hl : i ≤ l) (hm : m ≤ j) : Inc f l m :=
  fun a b ha hb hc => h a b (hl.trans ha) hb (hc.trans hm)

lemma Inc.le (h : Inc f i j) (hl : i ≤ l) (hm : m ≤ j) (hlm : l ≤ m) : f l ≤ f m := by
  rcases hlm.eq_or_lt with rfl|p
  · exact le_rfl
  exact (h l m hl p hm).le

def os (f : ℤ → ℝ) (i : ℤ) : ℕ → V
| 0 => uv (f i)
| k+1 => os f i k - uv (f (i+2*k+1)) + uv (f (i+2*k+2))

def es (f : ℤ → ℝ) (i : ℤ) (k : ℕ) := os f i k - uv (f (i+2*k+1))

variable (f) (i) (k : ℕ)
lemma os_last : os f i (k+1) = es f i k + uv (f (i+2*k+2)) := rfl
lemma es_first : es f i k = uv (f i) - os f (i+1) k := by
  induction k with
  | zero => simp [es,os]
  | succ k ih =>
    rw [es,os_last,ih,os]
    push_cast
    rw [show i+1+2*k+1=i+2*k+2 by omega,show i+1+2*k+2=i+2*((k:ℤ)+1)+1 by omega]
    abel
lemma os_mid : os f i (k+1) = uv (f i) - os f (i+1) k + uv (f (i+2*k+2)) := by
  rw [os_last, es_first]
lemma os_first : os f i (k+1) = uv (f i) - es f (i+1) k := by
  rw [os_mid, es,show i+1+2*k+1=i+2*k+2 by omega]; abel
lemma os_drop : os f i (k+1) = uv (f i) - uv (f (i+1)) + os f (i+2) k := by
  rw [os_first, es_first, show i+1+1=i+2 by omega]; abel

variable {f i k}
lemma proj_os (h : Inc f i (i+2*k)) (hπ : f (i+2*k) < f i + π) (x : V) :
    dp x (os f i k) ≤ √(sz x) := by
  induction k generalizing i x with
  | zero =>
    rw [os]
    nlinarith [Real.sq_sqrt (sz_nn x),Real.sqrt_nonneg (sz x),unit_coord x (f i)]
  | succ k ih =>
    let d := i + 2*k
    have ii : i + 2*↑(k+1) = d+2 := by dsimp [d]; omega
    rw [ii] at h hπ
    have id : i ≤ d := by dsimp [d]; omega
    have a := h.le (l:=i) (m:=i+1) (by omega) (by omega) (by omega)
    have b := h.le (l:=d) (m:=d+2) (by omega) (by omega) (by omega)
    by_cases hl : dp x (uv (f i)) ≤ dp x (uv (f (i+1)))
    · rw [os_drop,dp_add,dp_sub]
      have a' := h.le (l:=i) (m:=i+2) (by omega) (by omega) (by omega)
      have ii' : i+2+2*k = d+2 := by dsimp [d]; omega
      have t := ih (i:=i+2) (h.sub (by omega) (by omega)) (by rw [ii'];linarith) x
      linarith
    by_cases hr : dp x (uv (f (d+2))) ≤ dp x (uv (f (d+1)))
    · rw [os,dp_add,dp_sub]
      have t := ih (i:=i) (h.sub (by omega) (by dsimp [d]; omega)) (by change f d < _; linarith) x
      change dp x (os f i k) - dp x (uv (f (d+1))) + dp x (uv (f (d+2))) ≤ _
      linarith
    have s := dip (h i (i+1) (by omega) (by omega) (by omega))
      (h.le (by omega) (by omega) (by omega : i+1 ≤ d+1))
      (h (d+1) (d+2) (by omega) (by omega) (by omega)) hπ (not_le.mp hl) (not_le.mp hr)
    have bb := h.le (l:=i+1+2*k) (m:=d+2) (by omega) (by omega) (by dsimp [d]; omega)
    have t := ih (i:=i+1) (h.sub (by omega) (by dsimp [d]; omega)) (by linarith) (-x)
    simp only [dp_neg',sz_neg] at t
    rw [os_mid,dp_add,dp_sub]
    change dp x (uv (f i)) - dp x (os f (i+1) k) + dp x (uv (f (d+2))) ≤ _
    linarith

lemma disk_os (h : Inc f i (i+2*k)) (hπ : f (i+2*k) < f i + π) : sz (os f i k) ≤ 1 := by
  have p := proj_os h hπ (os f i k)
  change sz _ ≤ _ at p
  nlinarith [Real.sq_sqrt (sz_nn (os f i k)), sz_nn (os f i k)]

end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {f : ℤ → ℝ} {i : ℤ} {k : ℕ}

lemma es_drop (f : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    es f i (k+1) = uv (f i) - uv (f (i+1)) + es f (i+2) k := by
  rw [es_first,os_first,show i+1+1=i+2 by omega]; abel

lemma es_lt (P : V → ℝ) (hp : ∀ v w, P (v-w) = P v - P w)
    (hf : ∀ t u, i ≤ t → t < u → u ≤ i+2*k+1 → P (uv (f t)) < P (uv (f u))) :
    P (es f i k) < 0 := by
  induction k generalizing i with
  | zero =>
    simp only [es, os,Nat.cast_zero,mul_zero,add_zero,hp]
    exact sub_neg.mpr (hf _ _ le_rfl (by omega) (by omega))
  | succ k ih =>
    have ha : ∀ v w, P (v+w) = P v + P w := by
      intro v w
      rw [← sub_neg_eq_add, hp, ← zero_sub w, hp]
      have hz : P 0 = 0 := by rw [← sub_self (0:V),hp,sub_self]
      rw [hz];ring
    rw [es_drop,ha,hp]
    exact add_neg (sub_neg.mpr (hf _ _ le_rfl (by omega) (by omega)))
      (ih (i:=i+2) (fun t u a b c => hf t u (by omega) b (by omega)))

lemma dp_es (h : Inc f i (i+2*k+1)) (hπ : f (i+2*k+1) < f i + π) :
    0 < dp (uv (f i)) (es f i k) := by
  have e := es_lt (f:=f) (i:=i) (k:=k) (fun v => -dp (uv (f i)) v)
    (fun v w => by rw [dp_sub];ring) (by
      intro t u ht hu hb
      rw [neg_lt_neg_iff,dp_uv,dp_uv]
      apply cosine_drop
      · linarith [h.le (by omega) (by omega) ht]
      · linarith [h.le (l:=u) (by omega) le_rfl hb]
      linarith [h t u ht hu hb])
  simpa using e

lemma os_acute (h : Inc f i (i+2*↑(k+1))) (hπ : f (i+2*↑(k+1)) ≤ f i + π/2) :
    0 < det (uv (f i)) (os f i (k+1)) ∧
    0 < det (os f i (k+1)) (uv (f (i+2*↑(k+1)))) := by
  let j := i+2*↑(k+1)
  change Inc f i j at h
  change f j ≤ _ at hπ
  constructor
  · rw [os_first,dt_sub,dt_self,sub_pos]
    apply es_lt (fun v => det (uv (f i)) v) (dt_sub _)
    intro t u ht hu hb
    rw [dt_uv,dt_uv]
    have j' : i+1+2*k+1 = j := by dsimp [j];omega
    have p := h t u (by omega) hu (by omega)
    have q := h.le (l:=i) (m:=t) (by omega) (by omega) (by omega)
    have r := h.le (l:=u) (m:=j) (by omega) (by omega) (by omega)
    apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
  · have j' : i+2*k+2 = j := by dsimp [j];omega
    change 0 < det _ (uv (f j))
    rw [os_last,j',dt_add',dt_self,add_zero,det_flip,neg_pos]
    apply es_lt (fun v => det (uv (f j)) v) (dt_sub _)
    intro t u ht hu hb
    rw [dt_uv,dt_uv]
    have p := h t u (by omega) hu (by omega)
    have q := h.le (l:=i) (m:=t) (by omega) (by omega) (by omega)
    have r := h.le (l:=u) (m:=j) (by omega) (by omega) (by omega)
    apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith

lemma preceding_pos {a e d : ℝ} {W : V}
    (ha : a < e) (hd : e + π/2 < d) (hd' : d < a+π)
    (h₀ : 0 < dp (uv e) W) (h₁ : 0 < det (uv e) W) :
    0 < det (uv a) W := by
  rw [unit_resolve (uv a) W e]
  exact add_pos (mul_pos (dp_acute ha.le (by linarith)) h₁)
    (mul_pos (dt_pos ha (by linarith)) h₀)

lemma endpoint_neg {a b : ℝ} {W : V}
    (hb : a+π/2 < b) (hb' : b < a+π)
    (h₀ : sz W < 1) (h₁ : det (uv a) W < -det (uv a) (uv b)) :
    det W (uv b) < 0 := by
  have l := dt_pos (by linarith [pi_pos] : a < b) hb'
  have c := dp_obtuse hb hb'.le
  have p := unit_coord W a
  have q := unit_coord (uv b) a
  rw [sz_uv,dp_flip (uv b)] at q
  have w : dp W (uv a) < - dp (uv a) (uv b) := by by_contra! etc; nlinarith
  rw [unit_resolve W (uv b) a,det_flip W]
  nlinarith only [l,c,w,h₁,mul_lt_mul_of_pos_right w l,mul_lt_mul_of_neg_right h₁ c]

lemma preceding_neg {a e d : ℝ} {W : V}
    (ha : a < e) (hd : e+π/2 < d) (hd' : d < a+π)
    (h₀ : sz W < 1) (h₁ : det (uv e) W < -det (uv e) (uv d)) :
    det (uv a) W < -det (uv a) (uv d) := by
  have l := dt_pos ha (by linarith : e < a+π)
  have r := dt_pos (by linarith [pi_pos] : e < d) (by linarith : d < e+π)
  have t := dt_pos (by linarith [pi_pos] : a < d) hd'
  have f := endpoint_neg hd (by linarith) h₀ h₁
  have eq := cross (uv a) (uv e) (uv d) (W + uv d)
  simp only [dt_add,dt_add',dt_self,add_zero] at eq
  by_contra! g
  linarith only [eq,mul_neg_of_pos_of_neg l f,
    mul_neg_of_pos_of_neg t (show det (uv e) W + det (uv e) (uv d) < 0 by linarith),
    mul_nonneg (show 0 ≤ det (uv a) W + det (uv a) (uv d) by linarith) r.le]

lemma later_neg {a b c : ℝ} {W : V}
    (hb : a+π/2 < b) (hbc : b < c) (hc : c < a+π)
    (h₀ : sz W < 1) (h₁ : det (uv a) W < -det (uv a) (uv b)) :
    det W (uv c) < 0 := by
  have l := dt_pos (by linarith [pi_pos] : a < b) (by linarith : b < a+π)
  have r := dt_pos hbc (by linarith : c < b+π)
  have t := dt_pos (by linarith [pi_pos] : a < c) hc
  have f := endpoint_neg hb (by linarith) h₀ h₁
  have eq := cross W (uv a) (uv b) (uv c)
  rw [det_flip W (uv a),det_flip (uv c) (uv b)] at eq
  by_contra! g
  nlinarith only [g,eq,l,r,t,f,h₁,mul_neg_of_neg_of_pos f t,
    mul_neg_of_neg_of_pos (show det (uv a) W < 0 by linarith) r]

end CircleDB
end

/- The local sign recursion. Use a norm test (and a supplied table in the tie case)
for pairs or when shorter signs agree and the odd sum is nonzero. -/
noncomputable section
namespace CircleDB
open Real

def fit (s : Bool) (z : V) : Prop := if s then sz z ≤ 1 else 1 ≤ sz z
def raw (t : Bool) (z : V) : Bool := if sz z < 1 then true else if 1 < sz z then false else t
def chooseSign (l m : Bool) (p : V) (t : Bool) (z : V) : Bool :=
  if l = m ∧ p ≠ 0 then raw t z else l
abbrev Table := ℤ → ℕ → Bool
def col (f : ℤ → ℝ) (T : Table) (i : ℤ) : ℕ → Bool
| 0 => raw (T i 0) (es f i 0)
| k+1 => chooseSign (col f T i k) (col f T (i+1) k)
    (os f i (k+1)) (T i (k+1)) (es f i (k+1))

def Safe (a b : ℝ) (z : V) (s : Bool) : Prop :=
  ¬fit s z → a + π/2 < b ∧
  if s then 0 < det (uv a) z else det (uv a) z < -det (uv a) (uv b)

def InCone (a b : ℝ) (z : V) : Prop := 0 < det (uv a) z ∧ 0 < det z (uv b)
def Good (a b : ℝ) (p : V) (s : Bool) : Prop :=
  fit s (uv a - p) ∧ (p ≠ 0 → InCone a b (if s then p else -p))

variable {l m s t : Bool} {p z : V} {a b e d u : ℝ}
@[simp] lemma fit_yes : fit true z ↔ sz z ≤ 1 := Iff.rfl
@[simp] lemma fit_no : fit false z ↔ 1 ≤ sz z := Iff.rfl
lemma raw_fit (t : Bool) (z : V) : fit (raw t z) z := by
  unfold raw
  split
  · exact fit_yes.mpr (by linarith)
  split
  · exact fit_no.mpr (by linarith)
  cases t <;> simp <;> linarith

lemma raw_eq {t : Bool} (h : sz z = 1) : raw t z = t := by simp [raw,h]
lemma forced (h : chooseSign l m p t z = s) (f : ¬fit s z) :
    l = s := by
  unfold chooseSign at h
  split at h
  · exact (f (h ▸ raw_fit t z)).elim
  exact h

lemma same_end (h : chooseSign l m p t (p-uv b) = s) (g : s = m) :
    l = s ∧ fit s (p-uv b) := by
  unfold chooseSign at h
  split at h
  · exact ⟨by grind, h ▸ raw_fit t _⟩
  have e : p = 0 := by grind
  exact ⟨h,by cases s <;> simp [e]⟩

lemma other_end (h : chooseSign m l p t z = s) (g : s ≠ m) :
    l = m ∧ p ≠ 0 ∧ fit s z := by
  unfold chooseSign at h
  split at h
  · exact ⟨by grind,by grind, h ▸ raw_fit t _⟩
  exact (g h.symm).elim

lemma safe_yes (h : Safe a b z true) (f : 1 < sz z) :
    a + π/2 < b ∧ 0 < det (uv a) z := h (by simpa using f)
lemma safe_no (h : Safe a b z false) (f : sz z < 1) :
    a + π/2 < b ∧ det (uv a) z < -det (uv a) (uv b) := h (by simpa using f)

lemma next_plus (ha : a < e) (hud : u < d)
    (hd : e < d) (hdb : d < b) (hπ : b < a+π) (hp : sz p ≤ 1)
    (hl : Safe a u (p - uv d) true) (hm : Safe e d (uv a - p) false)
    (hf : 1 < sz (p - uv b)) :
    a+π/2 < b ∧ 0 < det (uv a) (p - uv b) := by
  rw [dt_sub,sub_pos]
  by_cases L : 1 < sz (p - uv d)
  · obtain ⟨h, t⟩ := safe_yes hl L
    rw [dt_sub] at t
    exact ⟨by linarith, by linarith [dt_dec (by linarith : a+π/2 ≤ d) hdb hπ.le]⟩
  by_cases M : sz (uv a - p) < 1
  · obtain ⟨h,t⟩ := safe_no hm M
    have g := preceding_neg ha h (by linarith) M t
    rw [dt_sub,dt_self] at g
    exact ⟨by linarith, by linarith [dt_dec (by linarith : a+π/2 ≤ d) hdb hπ.le]⟩
  exact far_inside (ha.trans hd) hdb hπ hp (by rw [sz_symm];linarith) hf (le_of_not_gt L)

lemma next_minus (ha : a < e) (hud : u < d) (hd : e < d)
    (hdb : d < b) (hπ : b < a+π) (h0 : 0 < dp (uv e) (uv a - p))
    (hl : Safe a u (p - uv d) false) (hm : Safe e d (uv a - p) true)
    (hf : sz (p - uv b) < 1) :
    a+π/2 < b ∧ det (uv a) (p-uv b) < -det (uv a) (uv b) := by
  by_cases M : 1 < sz (uv a-p)
  · obtain ⟨h,t⟩ := safe_yes hm M
    have g := preceding_pos ha h (by linarith) h0 t
    rw [dt_sub,dt_self] at g
    rw [dt_sub]
    exact ⟨by linarith,by linarith⟩
  have hn : p ≠ 0 := by rintro rfl; simp at hf
  have hf' := near_inside (ha.trans hd) hdb hπ (x:=p) (by rw [sz_symm];linarith) hf.le hn
  obtain ⟨h,t⟩ := safe_no hl hf'
  rw [dt_sub] at t ⊢
  exact ⟨by linarith,by linarith [dt_dec h.le hud (by linarith)]⟩

lemma safe_step (ha : a < e) (hud : u < d)
    (hd : e < d) (hdb : d < b) (hπ : b < a+π) (hp : sz p ≤ 1)
    (h0 : 0 < dp (uv e) (uv a - p))
    (hl : Safe a u (p - uv d) l) (hm : Safe e d (uv a - p) m) :
    Safe a b (p - uv b) (chooseSign l m p t (p - uv b)) := by
  generalize h : chooseSign l m p t (p-uv b) = s
  intro f
  have hs := forced h f
  subst l
  have g : s ≠ m := fun h' => f (same_end h h').2
  cases s <;> cases m <;> first | contradiction | skip
  · exact next_minus ha hud hd hdb hπ h0 hl hm (by simpa using f)
  · exact next_plus ha hud hd hdb hπ hp hl hm (by simpa using f)
end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {l m s t : Bool} {p z x : V} {a b e d c : ℝ}

lemma InCone.widen (h : InCone a b p) (he : e ≤ a) (hab : a < b) (hd : b ≤ d)
    (hπ : d < e+π) : InCone e d p := by
  have ab := dt_pos hab (by linarith)
  have ea := dt_nn he (by linarith)
  have eb := dt_pos (he.trans_lt hab) (by linarith)
  have ad := dt_pos (hab.trans_le hd) (by linarith)
  have bd := dt_nn hd (by linarith)
  have u := cross (uv e) (uv a) (uv b) p
  have v := cross p (uv a) (uv b) (uv d)
  rw [det_flip p (uv a),det_flip (uv d)] at v
  obtain ⟨f,g⟩ := h
  constructor
  · by_contra! q
    nlinarith only [u,q,ab,ea,eb,f,g,mul_nonneg ea g.le,mul_pos eb f]
  · by_contra! q
    nlinarith only [v,q,ab,ad,bd,f,g,mul_nonneg bd f.le,mul_pos ad g]

lemma disk_dp (h : sz x ≤ 1) (a : ℝ) : dp x (uv a) ≤ 1 := by
  nlinarith [unit_coord x a]

lemma neg_move (hb : a + π/2 < b) (hbc : b < c) (hπ : c < a+π)
    (hr : sz p ≤ 1) (h : det (uv a) p ≤ 0) :
    sz (uv a - p) < sz (uv a - (p - uv b + uv c)) := by
  have h₁ : 0 ≤ dp (uv a-p) (uv a) := by
    rw [dp_sub']
    change 0 ≤ sz _ - _
    rw [sz_uv];linarith [disk_dp hr a]
  have h₂ : dp (uv a-p) (uv a) < dp (uv a - (p - uv b + uv c)) (uv a) := by
    simp only [dp_sub',dp_add']
    rw [dp_flip (uv b),dp_flip (uv c)]
    have g : dp (uv a) (uv c) < dp (uv a) (uv b) := by
      rw [dp_uv,dp_uv]; apply cosine_drop <;> linarith [pi_pos]
    linarith
  have f := dt_dec hb.le hbc hπ.le
  have h₃ : 0 ≤ det (uv a) (uv a-p) := by simp [h]
  have h₄ : det (uv a) (uv a-p) < det (uv a) (uv a-(p-uv b+uv c)) := by
    simp only [dt_sub,dt_add]; linarith
  rw [← unit_coord _ a,← unit_coord (uv a - (p - uv b + uv c)) a]
  nlinarith only [h₁,h₂,h₃,h₄]

lemma neg_propagate (had : a < d) (hdb : d < b) (hbc : b < c) (hπ : c < a+π)
    (hr : sz p ≤ 1) (h : Good a d p false)
    (ha : d ≤ a+π/2 → InCone a d p) : Good a c (p-uv b+uv c) false := by
  have u : a+π/2 < d := by
    by_contra! w
    have g := (ha w).1
    have t : p ≠ 0 := by rintro rfl; simp at g
    have q := (h.2 t).1
    simp at q
    linarith
  have f : det (uv a) p ≤ 0 ∧ det p (uv c) ≤ 0 := by
    by_cases hp : p=0
    · simp [hp]
    have t : InCone a d (-p) := h.2 hp
    have l := t.widen (e:=a) le_rfl had (hdb.trans hbc).le hπ
    simpa using And.intro l.1.le l.2.le
  have obt := u.trans hdb
  constructor
  · exact fit_no.mpr ((fit_no.mp h.1).trans (neg_move obt hbc hπ hr f.1).le)
  intro _
  unfold InCone
  have g := dt_dec obt.le hbc hπ.le
  have t := dt_pos hbc (by linarith : c < b+π)
  simp only [Bool.false_eq_true,if_false,dt_neg,dt_neg',dt_add,dt_sub,dt_sub',dt_add',dt_self]
  constructor <;> linarith [f.1,f.2]

lemma safe_back {g : ℝ} (ha : a < e) (he : e < g) (hπ : b < a+π)
    (h : Safe g b (uv e - x) false) (h' : sz (uv e - x) < 1)
    (h'' : 0 ≤ det (uv a + uv b - x) (uv b)) : False := by
  obtain ⟨ob,n⟩ := safe_no h h'
  have w := endpoint_neg ob (by linarith) h' n
  rw [dt_sub'] at w
  rw [dt_sub',dt_add',dt_self] at h''
  linarith [dt_dec' ha (by linarith : e+π/2 ≤ b) hπ.le]

lemma pos_propagate {g : ℝ} {n : Bool} (ha : a < e) (he : e < g)
    (hg : g < b) (hbc : b < c) (hπ : c < a+π)
    (hA : fit true (uv a - x)) (hM : fit true (x-uv b))
    (hB : chooseSign true n x t (x-uv c) = true) (hN : Safe g b (uv e-x) n)
    (hU : 0 ≤ det (uv a + uv b - x) (uv b))
    (hP : c ≤ a+π/2 → InCone a c (uv a - x + uv c)) :
    Good a c (uv a - x + uv c) true := by
  have A := fit_yes.mp hA
  have B : sz (x-uv c) ≤ 1 := by
    by_cases eq : x=0
    · simp [eq]
    have k := near_inside ha (he.trans hg) (hbc.trans hπ) (x:=x)
      (by rw [sz_symm];exact A) (fit_yes.mp hM) eq
    cases n
    · exact (safe_back ha he (hbc.trans hπ) hN (by rw [sz_symm];exact k) hU).elim
    exact fit_yes.mp (same_end hB rfl).2
  have f : sz (uv a - x + uv c - uv a) ≤ 1 := by
    rw [show uv a - x + uv c - uv a = uv c - x by abel, sz_symm];exact B
  constructor
  · exact fit_yes.mpr (by rw [sz_symm]; exact f)
  intro ne
  by_cases obt : c ≤ a+π/2
  · exact hP obt
  exact cone_small (x:=uv a - x + uv c) (lt_of_not_ge obt) hπ f (by simpa only [add_sub_cancel_right] using A) ne

lemma outer_pos (ha : a < e) (he : e < b) (hbc : b < c) (hπ : c < a+π)
    (hV : Good e b x false) (hB : fit true (x-uv c)) :
    Good a c (uv a-x+uv c) true := by
  constructor
  · rw [show uv a - (uv a - x + uv c) = x-uv c by abel];exact hB
  have t := dt_pos (ha.trans (he.trans hbc)) hπ
  intro _
  by_cases hx : x=0
  · simp [InCone, hx,t]
  have h : InCone e b (-x) := hV.2 hx
  obtain ⟨l,r⟩ := h.widen ha.le he hbc.le hπ
  simp only [dt_neg,dt_neg'] at l r
  simp only [InCone,if_true,dt_sub,dt_sub',dt_add,dt_add',dt_self]
  constructor <;> linarith

lemma outer_neg (ha : a < e) (he : e < b) (hbc : b < c) (hπ : c < a+π)
    (hr : sz x ≤ 1) (hx : x ≠ 0) (hV : Good e b x true)
    (hB : fit false (x-uv c)) (hA : Safe a b (uv a-x) false) :
    Good a c (uv a-x+uv c) false := by
  constructor
  · rw [show uv a - (uv a - x + uv c) = x-uv c by abel];exact hB
  intro ne
  by_cases h : sz (uv a-x) < 1
  · obtain ⟨ob,t⟩ := safe_no hA h
    have j := later_neg ob hbc hπ h t
    have f := dt_dec ob.le hbc hπ.le
    simp only [InCone,Bool.false_eq_true,if_false,dt_neg,dt_neg',dt_add,dt_add',dt_self]
    constructor <;> linarith
  have q : InCone e b x := hV.2 hx
  have f := q.widen ha.le he hbc.le hπ
  have hc : x ≠ uv a + uv c := by rintro rfl; apply ne;abel
  obtain ⟨-,l,r⟩ := far_arc (ha.trans (he.trans hbc)) hπ hr
    (by rw [sz_symm];linarith) (fit_no.mp hB) f.1 f.2 hc
  simp only [InCone,Bool.false_eq_true,if_false,dt_neg,dt_neg',dt_add,dt_add',dt_self,dt_sub,dt_sub']
  constructor <;> linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {l m n s t r : Bool} {p x : V} {a b e d c g : ℝ}

lemma fit_gap (h : a < b) (hπ : b < a+π) (f : fit s (uv a-uv b)) :
    if s then b-a ≤ π/3 else π/3 ≤ b-a := by
  unfold fit at f
  rw [sz_sub,sz_uv,sz_uv,dp_uv] at f
  cases s <;> simp only [ite_true,Bool.false_eq_true,ite_false] at f ⊢ <;> by_contra! k
  · have j := cosine_drop (by linarith : 0 ≤ b-a) (by linarith : π/3 ≤ π) k
    linarith [cos_pi_div_three]
  · have j := cosine_drop (by linarith : 0 ≤ π/3) (by linarith : b-a ≤ π) k
    linarith [cos_pi_div_three]

lemma triple (h : a < b) (g : b < c) (hc : c < a+π)
    (l : fit s (uv a-uv b)) (r : fit s (uv b-uv c)) :
    Good a c (uv a-uv b+uv c) s := by
  constructor
  · rw [show uv a - (uv a-uv b+uv c)=uv b-uv c by abel];exact r
  intro ne
  have f := fit_gap h (by linarith) l
  have t := fit_gap g (by linarith) r
  have neq : ¬(b-a = π/3 ∧ c-b = π/3) := by
    rintro ⟨hl,hr⟩
    have eq : uv b = uv a + uv c := by
      apply at_corner (dt_pos (h.trans g) hc) <;>
        rw [dt_uv,dt_uv,← sin_pi_sub (c-a)] <;> congr 1 <;> linarith
    apply ne;rw [eq];abel
  cases s <;> simp only [InCone,ite_true,Bool.false_eq_true,ite_false,dt_neg,dt_neg',dt_add,
    dt_add',dt_sub,dt_sub',dt_self,dt_uv] at f t ⊢
  · have hl := sin_dec' (by linarith : c-a ≤ π) (by linarith : b-a < c-a) (by
      by_contra! hh;apply neq;constructor <;> linarith)
    have hr := sin_dec' (by linarith : c-a ≤ π) (by linarith : c-b < c-a) (by
      by_contra! hh;apply neq;constructor <;> linarith)
    constructor <;> linarith
  · have hl := sin_inc' (by linarith : 0 ≤ b-a) (by linarith : b-a < c-a) (by
      by_contra! hh;apply neq;constructor <;> linarith)
    have hr := sin_inc' (by linarith : 0 ≤ c-b) (by linarith : c-b < c-a) (by
      by_contra! hh;apply neq;constructor <;> linarith)
    constructor <;> linarith

lemma odd_step (ha : a < e) (he : e < g) (hg : g ≤ d) (hd : d < b)
    (hb : b < c) (hπ : c < a+π) (hpx : p-uv b = uv a-x)
    (hp : sz p ≤ 1) (hx : sz x ≤ 1)
    (hp' : d ≤ a+π/2 → InCone a d p)
    (hy' : c ≤ a+π/2 → InCone a c (uv a-x+uv c))
    (hN : Safe g b (uv e-x) n)
    (hA : Safe a b (p-uv b) s)
    (A : chooseSign l m p t (p-uv b) = s)
    (B : chooseSign m n x r (x-uv c) = s)
    (U : l = m → Good a d p m) (X : m = n → Good e b x m) :
    Good a c (p-uv b+uv c) s := by
  have hdb := hg.trans_lt hd
  have had : a < d := ha.trans (he.trans_le hg)
  by_cases h : s=m
  · subst h
    obtain ⟨hl,fitA⟩ := same_end A rfl
    have good := U hl
    cases s
    · exact neg_propagate had hd hb hπ hp good hp'
    have ht := good.1
    rw [show uv a-p=x-uv b by rw [sub_eq_iff_eq_add.mp hpx]; abel] at ht
    rw [hpx] at fitA ⊢
    apply pos_propagate ha he hdb hb hπ fitA ht B hN _ hy'
    rw [show uv a + uv b - x=p by rw [sub_eq_iff_eq_add.mp hpx];abel]
    by_cases ne : p=0
    · simp [ne]
    have inp : InCone a d p := good.2 ne
    exact (inp.widen le_rfl had hd.le (hb.trans hπ)).2.le
  obtain ⟨eq,ne,fitB⟩ := other_end B h
  have good := X eq.symm
  rw [hpx] at hA ⊢
  cases m <;> cases s <;> first | contradiction | skip
  · exact outer_pos ha (he.trans hdb) hb hπ good fitB
  · exact outer_neg ha (he.trans hdb) hb hπ hx ne good fitB hA

end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {f : ℤ → ℝ} {T : Table} {i : ℤ} {k : ℕ}
lemma safe (T : Table) (h : Inc f i (i+2*k+1)) (hπ : f (i+2*k+1) < f i + π) :
    Safe (f i) (f (i+2*k+1)) (es f i k) (col f T i k) := by
  induction k generalizing i with
  | zero =>
    rw [col]
    intro hf; exact (hf (raw_fit _ _)).elim
  | succ k ih =>
    let j := i + 2*↑(k+1) + 1
    let d := i + 2*↑(k+1)
    let u := i + 2*k + 1
    have d' : i+1+2*k+1=d := by dsimp [d];omega
    have t : i+2*k+2=d := by dsimp [d];omega
    have hu' : u < d := by dsimp [u,d];omega
    have dj : d < j := by dsimp [j,d];omega
    have iu : i < u := by dsimp [u];omega
    change Inc f i j at h
    change f j < _ at hπ
    have ha := h i (i+1) (by omega) (by omega) (by omega)
    have hu := h u d (by omega) hu' dj.le
    have hd := h (i+1) d (by omega) (by omega) dj.le
    have hj := h d j (by omega) dj le_rfl
    have hr := disk_os (k:=k+1) (i:=i) (h.sub (by omega) dj.le) (by change f d < _;linarith)
    have L := ih (i:=i) (h.sub le_rfl (hu'.trans dj).le) (by change f u < _;linarith)
    have M := ih (i:=i+1) (h.sub (by omega) (by omega)) (by rw [d'];linarith)
    have dpM := dp_es (i:=i+1) (k:=k) (h.sub (by omega) (by omega)) (by rw [d'];linarith)
    rw [d'] at M
    rw [show es f (i+1) k = uv (f i)-os f i (k+1) by rw [os_first];abel] at M dpM
    have eq : es f i k = os f i (k+1) - uv (f d) := by
      rw [os_last,t,add_sub_cancel_right]
    rw [eq] at L
    rw [col,es]
    exact safe_step ha hu hd hj hπ hr dpM L M

lemma good (h : Inc f i (i+2*↑(k+1))) (hπ : f (i+2*↑(k+1)) < f i + π)
    (eq : col f T i k = col f T (i+1) k) :
    Good (f i) (f (i+2*↑(k+1))) (os f i (k+1)) (col f T (i+1) k) := by
  induction k generalizing i with
  | zero =>
    have p := h i (i+1) (by omega) (by omega) (by omega)
    have q := h (i+1) (i+2) (by omega) (by omega) (by omega)
    have l : fit (col f T i 0) (es f i 0) := raw_fit _ _
    have r : fit (col f T (i+1) 0) (es f (i+1) 0) := raw_fit _ _
    rw [eq] at l
    simp only [es,os,Nat.cast_zero,mul_zero,add_zero,
      show i+1+1=i+2 by omega] at hπ l r ⊢
    exact triple p q hπ l r
  | succ k ih =>
    let d := i + 2*↑(k+1)
    let b := d+1
    let c := d+2
    have dc : i+2*↑(k+1+1)=c := by dsimp [c,d];omega
    have ib : i+1+2*↑(k+1)=b := by dsimp [b,d];omega
    have db : d < b := by dsimp [b];omega
    have bc : b < c := by dsimp [b,c];omega
    have gd : i+2 ≤ d := by dsimp [d];omega
    rw [dc] at h hπ
    have ha := h i (i+1) (by omega) (by omega) (by omega)
    have he := h (i+1) (i+2) (by omega) (by omega) (by omega)
    have hg := h.le (by omega) (by omega) gd
    have hd := h d b (by omega) db bc.le
    have hb := h b c (by omega) bc le_rfl
    have hi : Inc f i d := h.sub le_rfl (by omega)
    have hj : Inc f (i+1) (i+1+2*↑(k+1)) := h.sub (by omega) (by omega)
    have haπ : f d < f i+π := by linarith
    have heπ : f (i+1+2*↑(k+1)) < f (i+1)+π := by rw [ib];linarith
    have U := ih hi haπ
    have X := ih hj heπ
    rw [ib] at X
    have hA := safe (k:=k+1) T (h.sub (l:=i) le_rfl bc.le) (hb.trans hπ)
    rw [eq] at hA
    have g' : i+1+1+2*k+1=b := by dsimp [b,d];omega
    have hN := safe (k:=k) T (h.sub (l:=i+1+1) (by omega) (by omega)) (by
      rw [g', show i+1+1=i+2 by omega];linarith)
    rw [g'] at hN
    rw [show es f (i+1+1) k = uv (f (i+1))-os f (i+1) (k+1) by
      rw [os_first];abel,show i+1+1=i+2 by omega] at hN
    rw [show i+1+1=i+2 by omega] at X
    have heq : os f i (k+1) - uv (f b) = uv (f i) - os f (i+1) (k+1) :=
      es_first f i (k+1)
    have hA' : chooseSign (col f T i k) (col f T (i+1) k)
        (os f i (k+1)) (T i (k+1)) (os f i (k+1) - uv (f b)) = col f T (i+1) (k+1) := eq
    have hB' : chooseSign (col f T (i+1) k) (col f T (i+1+1) k)
        (os f (i+1) (k+1)) (T (i+1) (k+1)) (os f (i+1) (k+1) - uv (f c)) =
        col f T (i+1) (k+1) := by
      have t : c=i+1+2*↑(k+1)+1 := by omega
      rw [t]; rfl
    rw [show i+1+1=i+2 by omega] at hB'
    have hp' : f d ≤ f i + π/2 → InCone (f i) (f d) (os f i (k+1)) :=
      fun q => os_acute hi q
    have hy' : f c ≤ f i + π/2 → InCone (f i) (f c)
        (uv (f i)-os f (i+1) (k+1)+uv (f c)) := by
      intro q
      have tmp := os_acute (k:=k+1) (i:=i) (f:=f) (by rwa [dc]) (by rwa [dc])
      rw [dc,os_mid] at tmp
      exact tmp
    rw [dc,os]
    exact odd_step ha he hg hd hb hπ heq (disk_os hi haπ) (disk_os hj heπ)
      hp' hy' hN hA hA' hB' U (fun h => by rw [h]; exact X h)
end CircleDB
end

/- Twist by index parity so defects of a bit coloring are turns of an antiperiodic sign. -/
noncomputable section
namespace CircleDB
open Real
abbrev SeqB := ℤ → Bool
def tr (i : ℤ) (b : Bool) : Bool := if i % 2 = 0 then b else !b
def twist (w : SeqB) (i : ℤ) := tr i (w i)
def Turn (H : SeqB) (i : ℤ) : Prop := H (i-1) ≠ H i
def Anti (H : SeqB) (q : ℤ) : Prop := ∀ i, H (i+q) = !H i
def One (H : SeqB) (q : ℤ) : Prop :=
  ∀ ⦃i j : ℤ⦄, i < j → j < i+q → Turn H i → Turn H j → False

variable {H w : SeqB} {i j k q : ℤ} {b c : Bool}
@[simp] lemma tr_zero (b : Bool) : tr 0 b = b := rfl
@[simp] lemma tr_not (i : ℤ) (b : Bool) : tr i (!b) = !tr i b := by
  unfold tr;split <;> rfl
lemma tr_add (i j : ℤ) (b : Bool) : tr (i+j) b = tr i (tr j b) := by
  unfold tr; split_ifs <;> first | rfl | omega | simp
lemma tr_par (h : i%2 = j%2) (b : Bool) : tr i b = tr j b := by simp [tr,h]
lemma tr_diff (h : i%2 ≠ j%2) (b : Bool) : tr i b = !(tr j b) := by
  unfold tr; split_ifs <;> first | rfl | omega | simp
@[simp] lemma tr_succ (i : ℤ) (b : Bool) : tr (i+1) b = !tr i b := tr_diff (by omega) _
@[simp] lemma tr_prev (i : ℤ) (b : Bool) : tr (i-1) b = !tr i b := tr_diff (by omega) _
@[simp] lemma tr_inv (i : ℤ) (b : Bool) : tr i (tr i b) = b := by
  unfold tr;split <;> simp
@[simp] lemma tr_eq_iff : tr i b = tr i c ↔ b = c :=
  ⟨fun h => by simpa using congrArg (tr i) h,congrArg (tr i)⟩
lemma turn_iff : Turn (twist w) i ↔ w (i-1) = w i := by
  unfold Turn twist
  rw [tr_prev,← tr_not,ne_eq,tr_eq_iff]
  cases w (i-1) <;> cases w i <;> decide
lemma anti_twist (h : q%2=1) (hp : Function.Periodic w q) : Anti (twist w) q := by
  intro i
  simp only [twist,hp i]
  apply tr_diff;omega
lemma Anti.turn (h : Anti H q) (t : Turn H i) : Turn H (i+q) := by
  unfold Turn; rw [show i+q-1=i-1+q by omega,h,h]; simpa [Turn] using t

lemma transition (h : i ≤ j) (hn : H i ≠ H j) :
    ∃ k : ℤ, i < k ∧ k ≤ j ∧ Turn H k ∧ H k = H j := by
  induction j, h using Int.leInduction with
  | base => contradiction
  | succ j h ih =>
    by_cases he : H j = H (j+1)
    · rw [← he] at hn ⊢
      obtain ⟨k,f,g,t,e⟩ := ih hn
      exact ⟨k,f,by omega,t,e⟩
    exact ⟨j+1,by omega,le_rfl,by simpa [Turn] using he,rfl⟩

lemma one_of_same (h : Anti H q)
    (hf : ∀ ⦃i j⦄, i < j → j < i+q → Turn H i → Turn H j → H i = H j → False) : One H q := by
  intro i j hij hji u v
  by_cases g : H i = H j
  · exact hf hij hji u v g
  apply hf hji (by omega) v (h.turn u)
  rw [h i];cases a : H i <;> cases b : H j <;> simp_all only [Bool.not_true,Bool.not_false] <;> grind

lemma turn_middle (hij : i < j) (g : H i = H j) (t : Turn H j) :
    ∃ k, i < k ∧ k < j ∧ Turn H k ∧ H k ≠ H i := by
  have h : H i ≠ H (j-1) := by rw [g];exact t.symm
  obtain ⟨k,u,v,t,e⟩ := transition (by omega : i ≤ j-1) h
  exact ⟨k,u,by omega,t, e ▸ h.symm⟩

def Signed (s : Bool) (a : ℝ) : Prop := if s then 0 ≤ a else a ≤ 0
lemma signed_flip {x : ℝ} : Signed (!b) (-x) ↔ Signed b x := by cases b <;> simp [Signed]
lemma no_zig {a d e : ℝ} {p : V} (had : a < d) (hde : d < e) (he : e < a+π)
    (hne : p ≠ 0) (h₁ : 0 ≤ det (uv a) p) (h₂ : det (uv d) p ≤ 0)
    (h₃ : 0 ≤ det (uv e) p) : False := by
  have u := dt_pos had (by linarith : d < a+π)
  have v := dt_pos hde (by linarith : e < d+π)
  have t := dt_pos (had.trans hde) he
  have eq := cross p (uv a) (uv e) (uv d)
  rw [det_flip p (uv d),det_flip p (uv a),det_flip p (uv e)] at eq
  have m := mul_nonpos_of_nonpos_of_nonneg h₂ t.le
  have n := mul_nonneg h₁ v.le
  have l := mul_nonneg h₃ u.le
  have z : det (uv a) p = 0 := by by_contra! h;linarith [mul_pos (lt_of_le_of_ne h₁ (Ne.symm h)) v]
  have z' : det (uv e) p = 0 := by by_contra! h;linarith [mul_pos (lt_of_le_of_ne h₃ (Ne.symm h)) u]
  have f := project p (uv a) (uv e) p
  change sz p * _ = _ at f
  rw [det_flip p (uv e),z,z',neg_zero,mul_zero,mul_zero,zero_add] at f
  exact (mul_pos (sz_pos hne) t).ne' f

lemma one_arc {f : ℤ → ℝ} {p : V} (h : Anti H q) (hf : StrictMono f)
    (hπ : ∀ i, f (i+q) = f i+π) (hn : p ≠ 0)
    (hs : ∀ i, Turn H i → Signed (H i) (det (uv (f i)) p)) : One H q := by
  apply one_of_same h
  intro i j hij hji u v e
  obtain ⟨k,ik,kj,t,ne⟩ := turn_middle hij e v
  have a := hs i u
  have b := hs k t
  have c := hs j v
  have w := hf hji
  rw [hπ] at w
  rw [← e] at c
  cases q' : H i <;> cases k' : H k <;> simp [q',k',Signed] at ne a b c
  · exact no_zig (hf ik) (hf kj) w (neg_ne_zero.mpr hn) (by simpa using a) (by simpa using b) (by simpa using c)
  · exact no_zig (hf ik) (hf kj) w hn a b c

end CircleDB
end

noncomputable section
namespace CircleDB
open Real
variable {f : ℤ → ℝ} {q : ℤ} {T : Table} {k : ℕ}

lemma const_step {α : Type} {w : ℤ → α} (h : ∀ i, w (i+1) = w i) (i j : ℤ) : w i = w j := by
  suffices hs : ∀ a b : ℤ, a ≤ b → w b = w a by
    rcases le_total i j with hij|hji
    · exact (hs _ _ hij).symm
    exact hs _ _ hji
  intro a b hab
  induction b, hab using Int.leInduction with
  | base => rfl
  | succ b _ ih => exact (h b).trans ih

def vr (i : ℤ) (x : V) := if i%2 = 0 then x else -x
@[simp] lemma vr_inv (i : ℤ) (x : V) : vr i (vr i x) = x := by unfold vr;split <;> simp
lemma alternating {p : ℤ → V} (h : ∀ i, p (i+1) = -p i) (i : ℤ) : p i = vr i (p 0) := by
  have e : vr i (p i) = p 0 := by
    change vr i (p i) = vr 0 (p 0)
    apply const_step (w:=fun j => vr j (p j)) _ i 0
    intro j; rw [h];unfold vr;split_ifs <;> first | omega | simp
  rw [← e,vr_inv]

def Round (f : ℤ → ℝ) (k : ℕ) := ∀ i, f (i+(2*↑(k+1)+1)) = f i + π
def bases (f : ℤ → ℝ) (T : Table) (k : ℕ) (i : ℤ) := col f T (i+1) k
lemma round_step (h : Round f k) (i : ℤ) :
    os f (i+1) (k+1) = -os f i (k+1) := by
  have e := es_first f i (k+1)
  rw [es,add_assoc i,h i,uv_pi] at e
  rw [eq_neg_iff_add_eq_zero]
  apply sub_eq_zero.mp
  calc
    _ = (os f i (k+1)- -uv (f i)) - (uv (f i)-os f (i+1) (k+1)) := by abel
    _ = 0 := sub_eq_zero.mpr e
lemma round_phase (h : Round f k) (i : ℤ) :
    os f i (k+1) = vr i (os f 0 (k+1)) :=
  alternating (p:=fun j => os f j (k+1)) (round_step h) i
lemma round_nonzero (h : Round f k) (hne : os f 0 (k+1) ≠ 0) (i : ℤ) :
    os f i (k+1) ≠ 0 := by rw [round_phase h];unfold vr;split <;> simp [hne]
lemma round_cone (h : Round f k) (hf : StrictMono f) (i : ℤ)
    (hn : os f i (k+1) ≠ 0) (ht : Turn (twist (bases f T k)) i) :
    InCone (f i) (f (i + 2*↑(k+1))) (if bases f T k i then os f i (k+1) else -os f i (k+1)) := by
  rw [turn_iff] at ht
  unfold bases at ht
  rw [sub_add_cancel] at ht
  exact (good (f:=f) (i:=i) (fun _ _ _ h _ => hf h)
    (by rw [← h i];apply hf;omega) ht).2 hn
lemma one_round (h : Round f k) (hf : StrictMono f) (hn : os f 0 (k+1) ≠ 0)
    (hp : Function.Periodic (bases f T k) (2*↑(k+1)+1)) :
    One (twist (bases f T k)) (2*↑(k+1)+1) := by
  apply one_arc (anti_twist (by omega) hp) hf h hn
  intro i t
  have d := (round_cone h hf i (round_nonzero h hn i) t).1
  rw [round_phase h] at d
  unfold twist tr Signed
  unfold vr at d
  cases e : bases f T k i <;> by_cases e' : i%2=0 <;> simp [e,e'] at d ⊢ <;> linarith

lemma derivative {a b c d : ℝ} {p : V}
    (h : InCone a b p) (ha : a < b) (hb : b < c) (hc : c < d) (hπ : d < a+π) :
    sz (p-uv c) < sz (p-uv d) := by
  have ne := (h.widen le_rfl ha (show b ≤ (d+c)/2 by linarith) (by linarith)).2
  have e := mid_diff p c d
  rw [det_flip (uv _)] at e
  have g := sin_pos_of_pos_of_lt_pi (by linarith : 0 < (d-c)/2) (by linarith)
  rw [dist_uv,dist_uv]
  linarith [mul_pos g ne]

lemma lerp {a b c d : ℝ} {p : V} {l m r s : Bool}
    (h : l = m → Good a b p m) (ha : a < b) (hb : b < c) (hc : c < d) (hπ : d < a+π)
    (he : chooseSign l m p r (p-uv c) ≠ l) :
    chooseSign l m p s (p-uv d) = !m := by
  unfold chooseSign at he ⊢
  split at he
  · rename_i e
    obtain ⟨rfl,hn⟩ := e
    rw [if_pos ⟨rfl,hn⟩]
    have f := (h rfl).2 hn
    have u := raw_fit r (p-uv c)
    have v := raw_fit s (p-uv d)
    cases l
    · have w := derivative f ha hb hc hπ
      simp only [Bool.false_eq_true,ite_false] at w
      rw [dist_uv,dist_uv,dp_neg',dp_neg',sz_neg] at w
      simp only [Bool.not_false]
      by_contra! hn'
      cases e₁ : raw r (p-uv c) <;> cases e₂ : raw s (p-uv d) <;>
        simp [e₁,e₂,dist_uv] at he hn' u v
      linarith
    · have w := derivative f ha hb hc hπ
      simp only [ite_true] at w
      by_contra! hn'
      cases e₁ : raw r (p-uv c) <;> cases e₂ : raw s (p-uv d) <;>
        simp [e₁,e₂] at he hn' u v
      linarith
  contradiction
end CircleDB
end

/- Periodic words and the auxiliary game on a row of labels and a row of bits.
Echo asks that any two defects differ by a period of the input, not that
the input have full period. This distinction is essential for composite q. -/
noncomputable section
namespace CircleDB
open Function

abbrev Lab := ℤ → ℕ
def sh {A : Type} (w : ℤ → A) (i t : ℤ) := w (i+t)
def Seen {A : Type} (n : ℤ) (w w' : ℤ → A) := ∀ t : ℤ, 1 ≤ t → t ≤ n → w t = w' t
def Defect (C : SeqB) (i : ℤ) : Prop := C (i-1) = C i
def Echo {A : Type} (w : ℤ → A) (C : SeqB) : Prop :=
  ∀ ⦃i j⦄, Defect C i → Defect C j → Periodic w (j-i)
def Loop (q : ℤ) (C : SeqB → Bool) : Prop :=
  (∀ ⦃w w'⦄, Periodic w q → Periodic w' q → Seen (q-2) w w' → C w = C w') ∧
  ∀ ⦃w⦄, Periodic w q → Echo w (fun i => C (sh w i))

abbrev GameFn := Lab → SeqB → Bool
def Game (q : ℤ) (G : GameFn) : Prop :=
  (∀ ⦃p p' w w'⦄, Periodic p q → Periodic p' q → Periodic w q → Periodic w' q →
    Seen (q-1) p p' → Seen (q-2) w w' → G p w = G p' w') ∧
  ∀ ⦃p w⦄, Periodic p q → Periodic w q →
    Echo p (fun i => G (sh p i) (sh w i)) ∧ Echo w (fun i => G (sh p i) (sh w i))

def Full (q : ℤ) (G : GameFn) : Prop :=
  (∀ ⦃p w w'⦄, Periodic p q → Periodic w q → Periodic w' q →
    Seen (q-2) w w' → G p w = G p w') ∧
  ∀ ⦃p w⦄, Periodic p q → Periodic w q →
    Echo p (fun i => G (sh p i) (sh w i)) ∧ Echo w (fun i => G (sh p i) (sh w i))

variable {A : Type} {w w' : ℤ → A} {q i j r : ℤ}
@[simp] lemma sh0 (w : ℤ → A) : sh w 0 = w := by funext t;simp [sh]
lemma sh_sh (w : ℤ → A) (i j : ℤ) : sh (sh w i) j = sh w (i+j) := by
  funext t;simp [sh,add_assoc]
lemma sh_per (h : Periodic w q) (i : ℤ) : Periodic (sh w i) q := by
  intro t;unfold sh;rw [← add_assoc,h]
lemma sh_same (h : Periodic w q) (i : ℤ) : sh w (i+q) = sh w i := by
  funext t;unfold sh;rw [add_right_comm,h]
lemma sh_eq_iff : sh w i = sh w j ↔ Periodic w (j-i) := by
  constructor
  · intro h t;have e := congrFun h (t-i)
    unfold sh at e;rw [show i+(t-i)=t by omega,show j+(t-i)=t+(j-i) by omega] at e
    exact e.symm
  intro h;simpa using (sh_same h i).symm
lemma div_per (h : Periodic w q) (d : q ∣ r) : Periodic w r := by
  obtain ⟨k,rfl⟩ := d;rw [mul_comm];exact h.int_mul k
lemma mod_per (h : Periodic w q) (i : ℤ) : w (i%q) = w i := by
  rw [Int.emod_def,mul_comm];exact h.sub_int_mul_eq _
lemma per_ext (hp : 0 < q) (h : Periodic w q) (h' : Periodic w' q)
    (e : ∀ t, 0 ≤ t → t < q → w t = w' t) : w = w' := by
  funext i
  rw [← mod_per h i,← mod_per h' i]
  exact e _ (Int.emod_nonneg i hp.ne') (Int.emod_lt_of_pos i hp)

lemma def_shift {C : SeqB} (h : Periodic C q) (t : Defect C i) : Defect C (i+q) := by
  unfold Defect;rw [show i+q-1=i-1+q by omega,h,h];exact t

lemma echo_one {C : SeqB} (hp : 0 < q) (h : Periodic w q) (g : Periodic C q)
    (u : One (twist C) q) : Echo w C := by
  intro i j hi hj
  have b := Int.emod_nonneg (j-i) hp.ne'
  have c := Int.emod_lt_of_pos (j-i) hp
  by_cases d : (j-i)%q=0
  · exact div_per h (Int.dvd_of_emod_eq_zero d)
  have t := def_shift (g.int_mul (-((j-i)/q))) hj
  have f : j + -((j-i)/q)*q = i + (j-i)%q := by rw [Int.emod_def];ring
  rw [Int.cast_id,f] at t
  exact (u (i:=i) (j:=i+(j-i)%q) (by omega) (by omega)
    (turn_iff.mpr hi) (turn_iff.mpr t)).elim

lemma small_period (hp : 0 < q) (h : Periodic w q) :
    ∃ r : ℤ, 0 < r ∧ (∀ d : ℤ, Periodic w d ↔ r ∣ d) := by
  classical
  have t : ∃ n : ℕ, 0 < (n:ℤ) ∧ Periodic w ↑n :=
    ⟨q.toNat,by omega,by rwa [Int.toNat_of_nonneg hp.le]⟩
  let r : ℤ := Nat.find t
  have f : 0 < r ∧ Periodic w r := Nat.find_spec t
  refine ⟨r,f.1,fun d => ⟨fun hd => ?_,div_per f.2⟩⟩
  have p : Periodic w (d%r) := by rw [Int.emod_def,mul_comm];exact hd.sub_period (f.2.int_mul _)
  have l := Int.emod_nonneg d f.1.ne'
  have u := Int.emod_lt_of_pos d f.1
  apply Int.dvd_of_emod_eq_zero
  by_contra! n
  have g : Nat.find t ≤ (d%r).toNat :=
    Nat.find_min' t ⟨by omega,by rwa [Int.toNat_of_nonneg l]⟩
  unfold r at *
  omega

def basepoint (p : Lab) : Lab :=
  Classical.choose (show ∃ v, v ∈ Set.range (sh p) from ⟨p,0,sh0 p⟩)
lemma basepoint_mem (p : Lab) : ∃ i, sh p i = basepoint p :=
  Classical.choose_spec (show ∃ v, v ∈ Set.range (sh p) from ⟨p,0,sh0 p⟩)
lemma basepoint_sh (p : Lab) (i : ℤ) : basepoint (sh p i) = basepoint p := by
  have e : Set.range (sh (sh p i)) = Set.range (sh p) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩;exact ⟨i+j,(sh_sh p i j).symm⟩
    · rintro ⟨j,rfl⟩;exact ⟨j-i,by rw [sh_sh,show i+(j-i)=j by omega]⟩
  unfold basepoint
  congr 1

end CircleDB
end

noncomputable section
namespace CircleDB
open Function

def Least (p : Lab) (r : ℤ) : Prop := 0 < r ∧ ∀ d : ℤ, Periodic p d ↔ r ∣ d
def periodLen (p : Lab) : ℤ := by
  classical
  exact if h : ∃ r, Least p r then Classical.choose h else 0

variable {q r s a i j : ℤ} {p : Lab} {w w' : SeqB} {G : GameFn}
lemma Least.per (h : Least p r) : Periodic p r := (h.2 r).mpr (dvd_refl _)
lemma Least.sh (h : Least p r) (i : ℤ) : Least (CircleDB.sh p i) r := by
  refine ⟨h.1, fun d => ⟨fun hd => (h.2 d).mp ?_,fun hd => sh_per ((h.2 d).mpr hd) i⟩⟩
  intro t
  have e := hd (t-i)
  unfold CircleDB.sh at e
  rwa [← add_assoc,show i+(t-i)=t by omega] at e

lemma Least.val (h : Least p r) : periodLen p = r := by
  unfold periodLen
  have e : ∃ r, Least p r := ⟨r,h⟩
  rw [dif_pos e]
  have g := Classical.choose_spec e
  exact Int.dvd_antisymm g.1.le h.1.le ((g.2 r).mp h.per) ((h.2 _).mp g.per)

def At (p : Lab) (r a i : ℤ) := sh p a = basepoint p ∧ a ≤ i ∧ i < a+r
lemma Least.atExists (h : Least p r) (i : ℤ) : ∃ a, At p r a i := by
  obtain ⟨a,e⟩ := basepoint_mem p
  refine ⟨a+((i-a)/r)*r,?_,?_,?_⟩
  · simpa using (sh_same (h.per.int_mul ((i-a)/r)) a).trans e
  · have t := Int.emod_lt_of_pos (i-a) h.1
    have u := Int.emod_nonneg (i-a) h.1.ne'
    rw [Int.emod_def,mul_comm] at u;omega
  · have t := Int.emod_lt_of_pos (i-a) h.1
    rw [Int.emod_def,mul_comm] at t;omega

lemma Least.atUnique (h : Least p r) (u : At p r i a) (v : At p r j a) : i=j := by
  obtain ⟨e,e',e''⟩ := u
  obtain ⟨f,f',f''⟩ := v
  have d := (h.2 _).mp (sh_eq_iff.mp (e.trans f.symm))
  rcases lt_trichotomy i j with g|g|g
  · have := Int.le_of_dvd (show 0 < j-i by omega) d;omega
  · exact g
  have := Int.le_of_dvd (show 0 < -(j-i) by omega) (dvd_neg.mpr d)
  omega

def blockSeq (r : ℤ) (w : SeqB) (a i : ℤ) (j : Fin (r-1).toNat) : Bool :=
  w (a + i*r + j.val)
def rowP (r : ℤ) (w : SeqB) (a : ℤ) : Lab := fun i =>
  (Fintype.equivFin _ (blockSeq r w a i)).val
def rowW (r : ℤ) (w : SeqB) (a : ℤ) : SeqB := fun i => w (a+i*r+r-1)
def rowC (G : GameFn) (r : ℤ) (w : SeqB) (a : ℤ) := G (rowP r w a) (rowW r w a)
lemma row_shift (G : GameFn) (r : ℤ) (w : SeqB) (a j : ℤ) :
    rowC G r w (a+j*r) = G (sh (rowP r w a) j) (sh (rowW r w a) j) := by
  unfold rowC
  congr 1
  · funext t;unfold rowP sh;congr 2;funext x;unfold blockSeq;congr 1;ring
  funext t;unfold rowW sh;congr 1;ring
lemma row_sh (G : GameFn) (r : ℤ) (w : SeqB) (a j : ℤ) :
    rowC G r (sh w j) a = rowC G r w (j+a) := by
  unfold rowC
  congr 1
  · funext t;unfold rowP;congr 2;funext x;unfold blockSeq sh;congr 1;ring
  funext t;unfold rowW sh;congr 1;ring

lemma row_per (h : Periodic w (s*r)) (a : ℤ) :
    Periodic (rowP r w a) s ∧ Periodic (rowW r w a) s := by
  constructor
  · intro t;unfold rowP;congr 2;funext x;unfold blockSeq
    rw [show a+(t+s)*r+x.val = a+t*r+x.val+s*r by ring,h]
  intro t;unfold rowW
  rw [show a+(t+s)*r+r-1=a+t*r+r-1+s*r by ring,h]

lemma from_rows (h : 0 < r) (hp : Periodic (rowP r w a) s) (hw : Periodic (rowW r w a) s) :
    Periodic w (s*r) := by
  intro t
  let b := (t-a)/r
  let y := (t-a)%r
  have l : 0 ≤ y := Int.emod_nonneg _ h.ne'
  have u : y < r := Int.emod_lt_of_pos _ h
  have e : a+b*r+y = t := by dsimp [b,y]; rw [Int.emod_def]; ring
  by_cases g : y=r-1
  · have f := hw b
    unfold rowW at f
    rw [show a+(b+s)*r+r-1=a+b*r+y+s*r by rw [g];ring,
      show a+b*r+r-1=a+b*r+y by omega,e] at f
    exact f
  let x : Fin (r-1).toNat := ⟨y.toNat,by omega⟩
  have z : (x.val : ℤ)=y := by dsimp [x]; omega
  have e' := hp b
  unfold rowP at e'
  have f := congrFun ((Fintype.equivFin _).injective (Fin.ext e')) x
  unfold blockSeq at f
  rw [z,show a+(b+s)*r+y=a+b*r+y+s*r by ring,e] at f
  exact f

lemma row_local (g : Game s G) (h : 0 < r) (ha : a ≤ 0) (ha' : 0 < a+r)
    (hw : Periodic w (s*r)) (hw' : Periodic w' (s*r)) (e : Seen (s*r-2) w w') :
    rowC G r w a = rowC G r w' a := by
  obtain ⟨p,b⟩ := row_per hw a
  obtain ⟨p',b'⟩ := row_per hw' a
  apply g.1 p p' b b'
  · intro i hi ht
    unfold rowP;congr 2;funext t
    unfold blockSeq;apply e <;> have := t.isLt <;> have v : (t.val:ℤ) < r-1 := by omega
    · nlinarith
    · nlinarith
  intro i hi ht
  unfold rowW;apply e <;> nlinarith

def rowRule (G : GameFn) (r : ℤ) (p : Lab) (w : SeqB) : Bool := by
  classical
  exact decide (∃ a : ℤ, At p r a 0 ∧ tr (-a) (rowC G r w a) = true)
lemma row_spec (h : Least p r) (v : At p r a i) (G : GameFn) (w : SeqB) :
    rowRule G r (sh p i) (sh w i) = tr (i-a) (rowC G r w a) := by
  classical
  apply Bool.eq_iff_iff.mpr
  unfold rowRule;rw [decide_eq_true_eq]
  have m : At (sh p i) r (a-i) 0 := by
    obtain ⟨e,f,g⟩ := v
    exact ⟨by rw [sh_sh,basepoint_sh,show i+(a-i)=a by omega];exact e,by omega,by omega⟩
  constructor
  · rintro ⟨t,e,f⟩
    rw [(h.sh i).atUnique e m, row_sh,show i+(a-i)=a by omega,neg_sub] at f
    exact f
  intro f
  exact ⟨a-i,m,by rw [row_sh,show i+(a-i)=a by omega,neg_sub];exact f⟩

end CircleDB
end

noncomputable section
namespace CircleDB
open Function

variable {q r s a i j : ℤ} {p : Lab} {w : SeqB} {G : GameFn}

lemma row_def (h : Least p r) (hr : r%2=1)
    (u : Defect (fun t => rowRule G r (sh p t) (sh w t)) i) :
    sh p i = basepoint p ∧ rowC G r w (i-r) = rowC G r w i := by
  obtain ⟨a,v⟩ := h.atExists i
  simp only [Defect] at u
  rw [row_spec h v] at u
  have e : a=i := by
    obtain ⟨f,g,b⟩ := v
    by_contra! n
    have t : At p r a (i-1) := ⟨f,by omega,by omega⟩
    rw [row_spec h t,show i-1-a=i-a-1 by omega,tr_prev] at u
    simp at u
  subst a
  have rp := h.1
  have j : At p r (i-r) (i-1) := by
    have m : sh p (i-r)=sh p i := by
      symm;apply sh_eq_iff.mpr;rw [show i-r-i= -r by omega]
      exact h.per.neg
    exact ⟨m.trans v.1,by omega,by omega⟩
  rw [row_spec h j,sub_self,tr_zero,show i-1-(i-r)=r-1 by omega,
    tr_par (j:=0) (by omega),tr_zero] at u
  exact ⟨v.1,u⟩

lemma rows_echo (h : Least p r) (hr : r%2=1) (g : Game s G) (hw : Periodic w (s*r)) :
    let C := fun i => rowRule G r (sh p i) (sh w i)
    Echo p C ∧ Echo w C := by
  intro C
  have ded : ∀ ⦃i j⦄, Defect C i → Defect C j → Periodic p (j-i) ∧ Periodic w (j-i) := by
    intro i j ti tj
    obtain ⟨hi,ei⟩ := row_def h hr ti
    obtain ⟨hj,ej⟩ := row_def h hr tj
    have per := sh_eq_iff.mp (hi.trans hj.symm)
    refine ⟨per,?_⟩
    obtain ⟨x,hx⟩ := (h.2 _).mp per
    obtain ⟨u,v⟩ := row_per hw i
    obtain ⟨f,g'⟩ := g.2 u v
    let D := fun n => G (sh (rowP r w i) n) (sh (rowW r w i) n)
    have a : Defect D 0 := by
      unfold Defect D
      rw [← row_shift G,← row_shift G,show i+(0-1)*r=i-r by ring,zero_mul,add_zero]
      exact ei
    have b : Defect D x := by
      have l : i+x*r=j := by linarith
      unfold Defect D
      rw [← row_shift G,← row_shift G,show i+(x-1)*r=j-r by linarith,l]
      exact ej
    rw [hx,mul_comm,← sub_zero x]
    exact from_rows h.1 (f a b) (g' a b)
  exact ⟨fun _ _ a b => (ded a b).1,fun _ _ a b => (ded a b).2⟩

lemma split_odd (h : 0 < q) (ho : q%2=1) (hr : 1 < r) (d : r ∣ q) :
    let s := q/r
    q = s*r ∧ 0 < s ∧ s < q ∧ s%2=1 ∧ r%2=1 := by
  intro s
  have e : q = s*r := (Int.ediv_mul_cancel d).symm
  have hp : 0 < s := by
    by_contra! l;linarith [mul_nonpos_of_nonpos_of_nonneg l (show 0 ≤ r by omega)]
  have f : s < q := by nlinarith
  rw [e,Int.mul_emod] at ho
  have t : s%2=0 ∨ s%2=1 := by omega
  have u : r%2=0 ∨ r%2=1 := by omega
  refine ⟨e,hp,f,?_⟩
  rcases t with t|t <;> rcases u with u|u <;> simp [t,u] at ho ⊢

lemma full_rule (h : 0 < q) (ho : q%2=1) {L : SeqB → Bool} (l : Loop q L)
    (ih : ∀ s, 0 < s → s < q → s%2=1 → ∃ G, Game s G) : ∃ G, Full q G := by
  classical
  have ex : ∀ s, ∃ G, 0 < s → s < q → s%2=1 → Game s G := by
    intro s
    by_cases u : 0 < s ∧ s < q ∧ s%2=1
    · obtain ⟨G,g⟩ := ih s u.1 u.2.1 u.2.2
      exact ⟨G,fun _ _ _ => g⟩
    exact ⟨fun _ _ => true,by grind⟩
  choose G g using ex
  let F : GameFn := fun p w => if periodLen p = 1 then L w
    else rowRule (G (q/periodLen p)) (periodLen p) p w
  refine ⟨F,?_,?_⟩
  · intro p w w' hp hw hw' ev
    obtain ⟨r,u⟩ := small_period h hp
    change Least p r at u
    unfold F
    rw [u.val]
    by_cases eq : r=1
    · rw [if_pos eq, if_pos eq];exact l.1 hw hw' ev
    rw [if_neg eq,if_neg eq]
    have rp := u.1
    obtain ⟨e,z,t,b,-⟩ := split_odd h ho (by omega : 1 < r) ((u.2 q).mp hp)
    obtain ⟨a,j⟩ := u.atExists 0
    have f := row_local (g (q/r) z t b) rp j.2.1 j.2.2 (w:=w) (w' := w') (by rwa [← e])
      (by rwa [← e]) (by rwa [← e])
    have jw := row_spec u j (G (q/r)) w
    have jw' := row_spec u j (G (q/r)) w'
    rw [f,sh0,sh0] at jw
    rw [sh0,sh0] at jw'
    exact jw.trans jw'.symm
  intro p w hp hw
  obtain ⟨r,u⟩ := small_period h hp
  change Least p r at u
  have v : ∀ i, periodLen (sh p i) = r := fun i => (u.sh i).val
  by_cases eq : r=1
  · simp only [F,v,eq,ite_true]
    exact ⟨fun i j _ _ => (u.2 _).mpr (by rw [eq];exact one_dvd _),l.2 hw⟩
  simp only [F,v,if_neg eq]
  have rp := u.1
  obtain ⟨e,z,t,b,c⟩ := split_odd h ho (by omega : 1 < r) ((u.2 q).mp hp)
  exact rows_echo u c (g (q/r) z t b) (by rwa [← e])

end CircleDB
end

/- Resolving the auxiliary game. Rotate a weighted sum along the orbit; the missing
letter does not affect the imaginary part. Vanishing sums use the shorter game. -/
noncomputable section
namespace CircleDB
open Real Function Finset

def angle (q i : ℤ) := (i:ℝ) * π / (q:ℝ)
lemma angle_add (q i j : ℤ) : angle q (i+j) = angle q i + angle q j := by
  unfold angle;push_cast;ring
lemma angle_turn {q : ℤ} (h : 0 < q) (i : ℤ) : angle q (i+q) = angle q i + π := by
  rw [angle_add]; congr 1
  unfold angle
  have hp : (0:ℝ) < ↑q := by exact_mod_cast h
  field_simp
lemma angle_mono {q : ℤ} (h : 0 < q) : StrictMono (angle q) := by
  intro i j e
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast e) pi_pos)
    (by exact_mod_cast h)

def rotate (a : ℝ) : V →+ V where
  toFun v := (dp v (uv a), det (uv a) v)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
@[simp] lemma rot_zero {a : ℝ} {x : V} : rotate a x = 0 ↔ x=0 := by
  constructor
  · intro h;by_contra! g
    have e := congrArg Prod.fst h
    have f := congrArg Prod.snd h
    change dp x (uv a) = 0 at e
    change det (uv a) x = 0 at f
    have t := unit_coord x a
    rw [e,f] at t
    linarith [sz_pos g]
  exact fun g => by simp [g]

def flipV (i : ℤ) : V →+ V where
  toFun := vr i
  map_zero' := by simp [vr]
  map_add' x y := by unfold vr; split <;> simp [add_comm]
def weights (q : ℤ) (p : Lab) (j : ℤ) : V :=
  (p j) • vr j (uv (angle q j))
def mu (q : ℤ) (p : Lab) : V := ∑ j ∈ range q.toNat, weights q p j

variable {q : ℤ} {p p' : Lab}
lemma weights_per (h : q%2=1) (hq : 0 < q) (hp : Periodic p q) : Periodic (weights q p) q := by
  intro j
  unfold weights
  rw [hp,angle_turn hq,uv_pi]
  unfold vr;split_ifs <;> first | omega | rfl | simp

lemma sum_periodic {M : Type} [AddCommGroup M] {v : ℤ → M} (hq : 0 < q)
    (hv : Periodic v q) (i : ℤ) :
    ∑ j ∈ range q.toNat, v (i + ↑j) = ∑ j ∈ range q.toNat, v ↑j := by
  let s := fun t => ∑ j ∈ range q.toNat, v (t + ↑j)
  have step : ∀ i, s (i+1) = s i := by
    intro i
    have e := Finset.sum_range_succ (fun n : ℕ => v (i + ↑n)) q.toNat
    rw [Finset.sum_range_succ',Int.toNat_of_nonneg hq.le,hv] at e
    change ∑ j ∈ range q.toNat, v (i+1 + ↑j) = _
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,← add_assoc,
      add_right_comm i _ (1:ℤ),add_left_inj] using e
  simpa [s] using const_step step i 0

lemma wshift (q i : ℤ) (p : Lab) (j : ℤ) :
    rotate (angle q i) (weights q p (i+j)) = flipV i (weights q (sh p i) j) := by
  have t : rotate (angle q i) (uv (angle q (i+j))) = uv (angle q j) := by
    change (dp _ _, det _ _) = _
    rw [dp_flip,dp_uv,dt_uv,angle_add,add_sub_cancel_left]
    rfl
  unfold weights sh
  rw [map_nsmul,map_nsmul]
  have h : ∀ x, flipV i x = vr i x := fun _ => rfl
  rw [h]
  unfold vr
  split_ifs <;> first | omega | simp [t]
lemma mu_shift (h : q%2=1) (hq : 0 < q) (hp : Periodic p q) (i : ℤ) :
    rotate (angle q i) (mu q p) = vr i (mu q (sh p i)) := by
  change _ = flipV i _
  unfold mu
  rw [← sum_periodic hq (weights_per h hq hp) i,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun j _ => wshift _ _ _ _)

lemma mu_visible (hq : 0 < q) (e : Seen (q-1) p p') :
    mu q p + ((p' 0 : ℝ),0) = mu q p' + ((p 0 : ℝ),0) := by
  have a : q.toNat = (q.toNat-1)+1 := by omega
  have z (v : Lab) : weights q v 0 = ((v 0 : ℝ),0) := by
    ext <;> simp [weights,vr,uv,angle,nsmul_eq_mul]
  unfold mu
  rw [a,Finset.sum_range_succ',Finset.sum_range_succ',Nat.cast_zero,z,z]
  have eq : ∑ j ∈ range (q.toNat-1), weights q p ↑(j+1) =
      ∑ j ∈ range (q.toNat-1), weights q p' ↑(j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    unfold weights; rw [e _ (by omega) (by omega)]
  rw [eq]; abel
lemma score_seen (hq : 0 < q) (e : Seen (q-1) p p') : (mu q p).2 = (mu q p').2 := by
  simpa using congrArg Prod.snd (mu_visible hq e)
lemma mu_known (hq : 0 < q) (hp : Periodic p q) (hp' : Periodic p' q)
    (e : Seen (q-1) p p') (z : mu q p = 0) (z' : mu q p' = 0) : p=p' := by
  have eq := congrArg Prod.fst (mu_visible hq e)
  simp [z,z'] at eq
  apply per_ext hq hp hp'
  intro t ht h
  by_cases g : t=0
  · subst t; exact eq.symm
  exact e _ (by omega) (by omega)

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q : ℤ} {p : Lab} {w : SeqB} {G : GameFn}

def select (q : ℤ) (G : GameFn) (p : Lab) (w : SeqB) : Bool := by
  classical
  exact if 0 < (mu q p).2 then true else if (mu q p).2 < 0 then false else
    decide (∃ r : Lab, Periodic r q ∧ Seen (q-1) p r ∧ mu q r = 0 ∧ G r w = true)
lemma select_zero (hq : 0 < q) (hp : Periodic p q) (z : mu q p = 0) (G : GameFn) (w : SeqB) :
    select q G p w = G p w := by
  classical
  unfold select
  apply Bool.eq_iff_iff.mpr
  rw [z]
  simp only [Prod.snd_zero,lt_self_iff_false,if_false,decide_eq_true_eq]
  constructor
  · rintro ⟨r,hr,e,m,t⟩
    rwa [mu_known hq hp hr e z m]
  exact fun t => ⟨p,hp,fun _ _ _ => rfl,z,t⟩

lemma select_loc (hq : 0 < q) (f : Full q G) {p' : Lab} {w' : SeqB}
    (hw : Periodic w q) (hw' : Periodic w' q) (hp : Seen (q-1) p p') (hb : Seen (q-2) w w') :
    select q G p w = select q G p' w' := by
  classical
  unfold select
  rw [score_seen hq hp]
  split
  · rfl
  split
  · rfl
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨r,t,e,z,h⟩
    exact ⟨r,t,fun i a b => (hp i a b).symm.trans (e i a b),z,(f.1 t hw hw' hb).symm.trans h⟩
  rintro ⟨r,t,e,z,h⟩
  exact ⟨r,t,fun i a b => (hp i a b).trans (e i a b),z,(f.1 t hw hw' hb).trans h⟩

lemma select_signed (q : ℤ) (G : GameFn) (p : Lab) (w : SeqB) :
    Signed (select q G p w) (mu q p).2 := by
  unfold select
  split
  · simpa [Signed] using (show 0 < (mu q p).2 from by assumption).le
  split
  · simpa [Signed] using (show (mu q p).2 < 0 from by assumption).le
  unfold Signed;split <;> linarith

lemma game_exists (hq : 0 < q) (ho : q%2=1) (g : Full q G) : Game q (select q G) := by
  refine ⟨fun _ _ _ _ _ _ hw hw' hp hb => select_loc hq g hw hw' hp hb,?_⟩
  intro p w hp hw
  by_cases z : mu q p = 0
  · have t : ∀ i, mu q (sh p i) = 0 := by
      intro i
      have e := mu_shift ho hq hp i
      rw [z,map_zero] at e
      unfold vr at e;split at e <;> simpa using e.symm
    have a : ∀ i, select q G (sh p i) (sh w i) = G (sh p i) (sh w i) :=
      fun i => select_zero hq (sh_per hp i) (t i) _ _
    simp only [a]
    exact g.2 hp hw
  let C := fun i => select q G (sh p i) (sh w i)
  have hC : Periodic C q := fun i => by unfold C;rw [sh_same hp,sh_same hw]
  have o : One (twist C) q := by
    apply one_arc (anti_twist ho hC) (angle_mono hq) (angle_turn hq) z
    intro i _
    have e := congrArg Prod.snd (mu_shift ho hq hp i)
    change det (uv (angle q i)) (mu q p) = _ at e
    rw [e];unfold twist C tr vr
    split
    · exact select_signed _ _ _ _
    exact signed_flip.mpr (select_signed _ _ _ _)
  exact ⟨echo_one hq hp hC o,echo_one hq hw hC o⟩

lemma aux_games {q : ℤ} (hq : 0 < q) (ho : q%2=1)
    (loop : ∀ s, 0 < s → s ≤ q → s%2=1 → ∃ C, Loop s C) :
    ∃ G, Game q G := by
  obtain ⟨C,l⟩ := loop q hq le_rfl ho
  have ih : ∀ s, 0 < s → s < q → s%2=1 → ∃ G, Game s G :=
    fun s hs ht h => aux_games hs h (fun t a b c => loop t a (b.trans ht.le) c)
  obtain ⟨G,g⟩ := full_rule hq ho l ih
  exact ⟨_,game_exists hq ho g⟩
termination_by q.toNat
decreasing_by omega
end CircleDB
end

/- List the rises at which the next rise is at odd distance. These active marks
are cyclically ordered and change parity at each step. -/
noncomputable section
namespace CircleDB
open Function Finset

abbrev Marks := ℤ → ℤ
def Rise (w : SeqB) (i : ℤ) := w i = false ∧ w (i+1) = true
def Gap (w : SeqB) (a b : ℤ) :=
  Rise w a ∧ Rise w b ∧ a < b ∧ ∀ t, Rise w t → a < t → b ≤ t
def Act (w : SeqB) (a : ℤ) := ∃ b, Gap w a b ∧ a%2 ≠ b%2
def Listed (w : SeqB) (A : Marks) := StrictMono A ∧ ∀ a, Act w a ↔ ∃ i, A i = a
def Wrap (q k : ℤ) (A : Marks) := ∀ i, A (i+k) = A i + q

variable {q i j a b c t : ℤ} {w : SeqB} {A : Marks}
lemma get_first {P : ℤ → Prop} (h : P b) (l : a ≤ b) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ P y ∧ ∀ t, P t → a ≤ t → y ≤ t := by
  classical
  let D := (Icc a b).filter P
  have hb : b ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨l, le_rfl⟩,h⟩
  have hn : D.Nonempty := ⟨b,hb⟩
  obtain ⟨ht,hp⟩ := mem_filter.mp (min'_mem D hn)
  obtain ⟨e,f⟩ := mem_Icc.mp ht
  refine ⟨_,e,f,hp,?_⟩
  intro t pt ht
  by_cases u : t ≤ b
  · exact min'_le _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,u⟩,pt⟩)
  exact f.trans (le_of_not_ge u)

lemma get_last {P : ℤ → Prop} (h : P a) (l : a ≤ b) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ P y ∧ ∀ t, P t → t ≤ b → t ≤ y := by
  classical
  let D := (Icc a b).filter P
  have ha : a ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,l⟩,h⟩
  have hn : D.Nonempty := ⟨a,ha⟩
  obtain ⟨ht,hp⟩ := mem_filter.mp (max'_mem D hn)
  obtain ⟨e,f⟩ := mem_Icc.mp ht
  refine ⟨_,e,f,hp,?_⟩
  intro t pt ht
  by_cases u : a ≤ t
  · exact le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨u,ht⟩,pt⟩)
  exact (le_of_not_ge u).trans e

lemma Rise.sep (h : Rise w a) (h' : Rise w b) (g : a < b) : a+2 ≤ b := by
  by_contra! z
  have e : b=a+1 := by omega
  exact Bool.false_ne_true (h'.1.symm.trans (e.symm ▸ h.2))
lemma Act.rise (h : Act w a) : Rise w a := by obtain ⟨_,g,-⟩ := h;exact g.1
lemma Act.sep (h : Act w a) (h' : Rise w b) (g : a < b) : a+3 ≤ b := by
  obtain ⟨y,v,p⟩ := h
  have e := v.1.sep v.2.1 v.2.2.1
  have t := v.2.2.2 b h' g
  omega
lemma rise_add (hp : Periodic w q) (a : ℤ) : Rise w (a+q) ↔ Rise w a := by
  simp [Rise,add_right_comm a q 1,hp a,hp (a+1)]
lemma act_move (hp : Periodic w q) (h : Act w a) : Act w (a+q) := by
  obtain ⟨b,g,v⟩ := h
  refine ⟨b+q,⟨(rise_add hp _).mpr g.1,(rise_add hp _).mpr g.2.1,
    by have := g.2.2.1;omega,?_⟩,by omega⟩
  intro t u p
  have e : Rise w (t-q) := by apply (rise_add hp _).mp;simpa
  have f := g.2.2.2 _ e (by omega);omega
lemma act_add (hp : Periodic w q) (a : ℤ) : Act w (a+q) ↔ Act w a :=
  ⟨fun e => by simpa using act_move hp.neg e,act_move hp⟩

lemma even_chain (ha : Rise w a) (hb : Rise w b) (h : a ≤ b)
    (u : ∀ t, a ≤ t → t < b → ¬ Act w t) : a%2=b%2 := by
  by_contra n
  obtain ⟨t,f,g,⟨p,p'⟩,m⟩ := get_first (P:=fun i => Rise w i ∧ a%2 ≠ i%2) ⟨hb, n⟩ h
  obtain ⟨s,v,l,r,M⟩ := get_last ha (show a ≤ t-1 by omega)
  have d : a%2=s%2 := by
    by_contra x;have := m s ⟨r,x⟩ v;omega
  apply u s v (by omega)
  refine ⟨t,⟨r,p,by omega,?_⟩,by omega⟩
  intro i ri hsi; by_contra! x;have := M i ri (by omega);omega

lemma next_parity (ha : Act w a) (hb : Rise w b) (h : a < b)
    (u : ∀ t, a < t → t < b → ¬ Act w t) : a%2 ≠ b%2 := by
  obtain ⟨t,g,p⟩ := ha
  have e := even_chain g.2.1 hb (g.2.2.2 _ hb h)
    (fun i hi => u i (g.2.2.1.trans_le hi))
  omega

lemma act_exists (hp : Periodic w q) (hq : 0 < q) (ho : q%2=1) (a : ℤ) (ha : Rise w a) :
    ∃ i, Act w i := by
  by_contra! no
  have e := even_chain ha ((rise_add hp _).mpr ha) (by omega) (fun t _ _ => no t)
  omega

lemma listed_exists (hp : Periodic w q) (hq : 0 < q) (h : ∃ a, Act w a) :
    ∃ A, Listed w A := by
  classical
  let W := {i // Act w i}
  have : Nonempty W := by obtain ⟨x,e⟩ := h; exact ⟨x,e⟩
  have : NoMaxOrder W := ⟨fun i => ⟨⟨i.1+q,act_move hp i.2⟩, show i.1 < i.1+q by omega⟩⟩
  have : NoMinOrder W := ⟨fun i => ⟨⟨i.1+ -q,act_move hp.neg i.2⟩, show i.1+ -q < i.1 by omega⟩⟩
  let _ : SuccOrder W := LinearLocallyFiniteOrder.succOrder W
  let _ : PredOrder W := LinearLocallyFiniteOrder.predOrder W
  let F : ℤ ≃o W := orderIsoIntOfLinearSuccPredArch.symm
  exact ⟨fun i => (F i).1, fun _ _ h => F.strictMono h,fun a =>
    ⟨fun t => ⟨F.symm ⟨a,t⟩,by simp⟩,by rintro ⟨i,rfl⟩;exact (F i).2⟩⟩

lemma Listed.active (h : Listed w A) (i : ℤ) : Act w (A i) := (h.2 _).mpr ⟨_,rfl⟩
lemma Listed.between (h : Listed w A) (l : A i < t) (r : t < A (i+1)) : ¬Act w t := by
  intro e
  obtain ⟨j,rfl⟩ := (h.2 _).mp e
  have := h.1.lt_iff_lt.mp l
  have := h.1.lt_iff_lt.mp r
  omega
lemma Listed.gap (h : Listed w A) (i : ℤ) : A i+3 ≤ A (i+1) :=
  (h.active i).sep (h.active _).rise (h.1 (by omega))
lemma Listed.par (h : Listed w A) (i : ℤ) : A i%2 ≠ A (i+1)%2 :=
  next_parity (h.active i) (h.active _).rise (h.1 (by omega)) (fun _ => h.between)

lemma Listed.wrap (h : Listed w A) (hp : Periodic w q) (hq : 0 < q) (ho : q%2=1) :
    ∃ k : ℤ, Wrap q k A ∧ 0 < k ∧ k%2=1 ∧ 3*k ≤ q := by
  obtain ⟨k,v⟩ := (h.2 _).mp (act_move hp (h.active 0))
  have step (i : ℤ) : A (i+1+k) = A (i+1)+q ↔ A (i+k) = A i+q := by
    rw [show i+1+k=i+k+1 by omega]
    have s := h.gap (i+k)
    have t := h.gap i
    constructor
    · intro e
      rcases lt_trichotomy (A (i+k)) (A i+q) with a|a|a
      · exact (h.between a (by omega) (act_move hp (h.active i))).elim
      · exact a
      exact (h.between (i:=i) (t:=A (i+k)+ -q) (by omega) (by omega)
        (act_move hp.neg (h.active _))).elim
    intro e
    rcases lt_trichotomy (A (i+k+1)) (A (i+1)+q) with a|a|a
    · exact (h.between (i:=i) (t:=A (i+k+1)+ -q) (by omega) (by omega)
        (act_move hp.neg (h.active _))).elim
    · exact a
    exact (h.between (i:=i+k) (by omega) a (act_move hp (h.active (i+1)))).elim
  have w : Wrap q k A := by
    intro i;have e := const_step (w:=fun j => A (j+k) = A j+q) (fun t => propext (step t)) i 0
    rw [e];simpa
  have u := h.1.lt_iff_lt.mp (show A 0 < A k by omega)
  have b : ∀ i : ℤ, 0 ≤ i → (A i-A 0)%2 = i%2 ∧ 3*i ≤ A i-A 0 := by
    intro i hi
    induction i,hi using Int.leInduction with
    | base => simp
    | succ i _ ih => have := h.gap i;have := h.par i;omega
  exact ⟨k,w,u,by have := b k u.le;omega,by have := b k u.le;omega⟩

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q m i j a b c d : ℤ} {A Y : Marks} {v w : SeqB}

lemma locate (h : StrictMono A) (s : ℤ) : ∃ i, A i < s ∧ s ≤ A (i+1) := by
  have g (i j : ℤ) (hij : i ≤ j) : A i + (j-i) ≤ A j := by
    induction j,hij using Int.leInduction with
    | base => simp
    | succ j _ ih => have := h (show j < j+1 by omega);omega
  let b := max 0 (s-A 0)
  let a := min 0 (s-A 0-1)
  have p := g a 0 (min_le_left _ _)
  have t := g 0 b (le_max_left _ _)
  obtain ⟨i,_,l,z,u⟩ := get_last (P:=fun x => A x < s) (a:=a) (b:=b)
    (by dsimp [a] at *;omega) (by dsimp [a,b];omega)
  refine ⟨i,z,?_⟩
  by_contra! he
  have e := h (show i < i+1 by omega)
  have q : i+1 ≤ b := by
    by_contra! x
    have f : i=b := by omega
    subst i
    dsimp [b] at *
    omega
  have := u (i+1) he q;omega

def code (w : SeqB) (a b : ℤ) : ℕ :=
  Encodable.encode (List.ofFn (fun j : Fin (b-a-1).toNat => w (a+j.val)))
lemma code_eq (h : b-a=d-c) (e : ∀ t, a ≤ t → t ≤ b-2 → w t = v (c+(t-a))) :
    code w a b = code v c d := by
  unfold code;congr 1;rw [h]
  congr 1;funext j
  have z := j.isLt
  rw [e _ (by omega) (by omega),show c+(a+j.val-a)=c+j.val by omega]
lemma code_decode (l : a < b) (l' : c < d) (e : code w a b = code v c d) :
    b-a=d-c ∧ ∀ t, a ≤ t → t ≤ b-2 → w t = v (c+(t-a)) := by
  have p := Encodable.encode_injective e
  have t := congrArg List.length p
  simp only [List.length_ofFn] at t
  have s : b-a=d-c := by omega
  rw [s] at p
  refine ⟨s,?_⟩
  intro x ha hb
  have j : (x-a).toNat < (d-c-1).toNat := by omega
  have k := congrArg (fun l : List Bool => l[(x-a).toNat]?) p
  simpa [List.getElem?_ofFn, show (x-a).toNat < (d-c).toNat - 1 by omega,show ((x-a).toNat : ℤ)=x-a by omega] using k

def labels (A : Marks) (w : SeqB) (i : ℤ) := code w (A i) (A (i+1))
def trail (A : Marks) (w : SeqB) (i : ℤ) := w (A (i+1)-1)
lemma marks_per (h : Wrap q m A) (hp : Periodic w q) :
    Periodic (labels A w) m ∧ Periodic (trail A w) m := by
  constructor
  · intro i;unfold labels
    rw [show i+m+1=i+1+m by omega,h,h]
    apply code_eq (by omega)
    intro t _ _
    rw [show A i+(t-(A i+q))=t-q by omega,hp.sub_eq]
  intro i;unfold trail
  rw [show i+m+1=i+1+m by omega,h,show A (i+1)+q-1=A (i+1)-1+q by omega,hp]

lemma marks_decode (h : StrictMono A) (l : Periodic (labels A w) (j-i))
    (t : Periodic (trail A w) (j-i)) :
    Periodic w (A j-A i) := by
  have e (u : ℤ) := code_decode (h (show u+(j-i)<u+(j-i)+1 by omega))
    (h (show u < u+1 by omega)) (w:=w) (v:=w) (l u)
  have shift (u : ℤ) : A (u+(j-i)) = A u + (A j-A i) := by
    have s : ∀ u, A (u+1+(j-i))-A (u+1) = A (u+(j-i))-A u := by
      intro u;rw [show u+1+(j-i)=u+(j-i)+1 by omega];have := (e u).1;omega
    have g := const_step (w:=fun u => A (u+(j-i))-A u) s u i
    rw [show i+(j-i)=j by omega] at g;omega
  intro x
  obtain ⟨u,a,b⟩ := locate h (x+1)
  by_cases z : x=A (u+1)-1
  · have f := t u
    unfold trail at f
    rw [show u+(j-i)+1=u+1+(j-i) by omega,shift,show A (u+1)+(A j-A i)-1=x+(A j-A i) by omega,← z] at f
    exact f
  have f := (e u).2 (x+(A j-A i)) (by rw [shift];omega)
    (by rw [show u+(j-i)+1=u+1+(j-i) by omega,shift];omega)
  rwa [show A u+(x+(A j-A i)-A (u+(j-i)))=x by rw [shift];omega] at f

def letterC (G : GameFn) (A : Marks) (w : SeqB) (i : ℤ) :=
  G (sh (labels A w) i) (sh (trail A w) i)
lemma letter_echo {G : GameFn} (g : Game m G) (h : Listed w A)
    (u : Wrap q m A) (hp : Periodic w q)
    (x : Defect (letterC G A w) i) (y : Defect (letterC G A w) j) :
    Periodic w (A j-A i) := by
  obtain ⟨p,t⟩ := marks_per u hp
  exact marks_decode h.1 ((g.2 p t).1 x y) ((g.2 p t).2 x y)

end CircleDB
end

/- Visibility and translation covariance. The value on a visible list uses only
letters within the window, allowing for uncertainty at the right endpoint. -/
noncomputable section
namespace CircleDB
open Function Real
abbrev Aux := ℤ → GameFn
abbrev Mask := ℤ → Prop
def ray (q : ℤ) (A : Marks) (i : ℤ) := angle q (A i)

def Shifted (A Y : Marks) (r d i j : ℤ) :=
  ∀ t, i ≤ t → t ≤ j → Y (t+r) = A t+d
variable {A Y : Marks} {r d i j q : ℤ} {k : ℕ} {T U : Table}

lemma rot_ray (q d t : ℤ) :
    rotate (angle q d) (uv (angle q (t+d))) = uv (angle q t) := by
  change (dp _ _,det _ _) = _
  rw [dp_flip,dp_uv,dt_uv,angle_add,add_sub_cancel_right]
  rfl
lemma rot_sz (a : ℝ) (v : V) : sz (rotate a v) = sz v := by
  change dp v (uv a) * dp v (uv a) + det (uv a) v * det (uv a) v = _
  simpa [pow_two] using unit_coord v a
lemma rot_inj (a : ℝ) : Injective (rotate a) := by
  intro v w e
  exact sub_eq_zero.mp ((rot_zero (a:=a)).mp (by rw [map_sub,e,sub_self]))
lemma os_cov (q : ℤ) (h : Shifted A Y r d i (i+2*k)) :
    rotate (angle q d) (os (ray q Y) (i+r) k) = os (ray q A) i k := by
  induction k with
  | zero => simp only [os,ray,h i le_rfl (by omega),rot_ray]
  | succ k ih =>
    rw [os,os,map_add,map_sub,ih (fun t a b => h t a (by omega))]
    unfold ray
    rw [show i+r+2*k+1=i+2*k+1+r by omega,show i+r+2*k+2=i+2*k+2+r by omega,
      h _ (by omega) (by omega), h _ (by omega) (by omega),rot_ray,rot_ray]

lemma es_cov (q : ℤ) (h : Shifted A Y r d i (i+2*k+1)) :
    rotate (angle q d) (es (ray q Y) (i+r) k) = es (ray q A) i k := by
  rw [es,es,map_sub,os_cov q (fun t a b => h t a (by omega))]
  unfold ray;rw [show i+r+2*k+1=i+2*k+1+r by omega,h _ (by omega) (by omega),rot_ray]

lemma col_cov (q : ℤ) (h : Shifted A Y r d i (i+2*k+1))
    (ht : ∀ j l, i ≤ j → j+2*(l:ℕ)+1 ≤ i+2*k+1 → U (j+r) l = T j l) :
    col (ray q Y) U (i+r) k = col (ray q A) T i k := by
  have u := congrArg sz (es_cov q h)
  rw [rot_sz] at u
  induction k generalizing i with
  | zero =>
    rw [col,col,ht _ _ le_rfl le_rfl]
    unfold raw;rw [u]
  | succ k ih =>
    have sub (j : ℤ) (l : i ≤ j) (b : j ≤ i+1) :
        col (ray q Y) U (j+r) k = col (ray q A) T j k := by
      have s : Shifted A Y r d j (j+2*k+1) := fun t a c => h t (by omega) (by omega)
      apply ih s (fun t l' a c => ht t l' (by omega) (by omega))
      simpa only [rot_sz] using congrArg sz (es_cov q s)
    have f := os_cov q (k:=k+1) (i:=i) (fun t a b => h t a (by omega))
    have p := rot_zero (a:=angle q d) (x:=os (ray q Y) (i+r) (k+1))
    rw [f] at p
    rw [col,col,show i+r+1=i+1+r by omega,sub i le_rfl (by omega),
      sub (i+1) (by omega) le_rfl,ht _ _ le_rfl le_rfl]
    unfold chooseSign raw
    simp only [ne_eq,p,u]

def sizeK (k : ℕ) : ℤ := 2*↑(k+1)+1

structure Phantom (q : ℤ) (A : Marks) (i : ℤ) (k : ℕ) (z : ℤ) : Prop where
  lo : A (i+2*k+1) < z
  hi : z < A i+q
  vec : es (ray q A) i k = -uv (angle q z)

def MatchBits (w v : SeqB) (D : Mask) (l z δ : ℤ) :=
  ∀ t, l ≤ t → t ≤ z-2 → D t → w t = v (t+δ)

structure Witness (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (D : Mask)
    (i : ℤ) (k : ℕ) (z : ℤ) where
  ph : Phantom q A i k z
  v : SeqB
  Y : Marks
  a : ℤ
  δ : ℤ
  pv : Periodic v q
  list : Listed v Y
  wrap : Wrap q (sizeK k) Y
  start : Y a = z-q+δ
  aligned : ∀ t, i ≤ t → t ≤ i+2*k+1 → Y (a+1+(t-i)) = A t+δ
  bits : MatchBits w v D (A i) z δ
  out : letterC (G (sizeK k)) Y v a = true

def hints (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (D : Mask) (i : ℤ) (k : ℕ) : Bool := by
  classical
  exact decide (∃ z, Nonempty (Witness q G A w D i k z))
def right (R : ℤ) : Mask := fun t => t ≤ R
def allBits : Mask := fun _ => True
def value (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (D : Mask) :=
  col (ray q A) (hints q G A w D)

variable {G : Aux} {w v : SeqB} {D E : Mask} {z : ℤ}
lemma hit : hints q G A w D i k = true ↔ ∃ z, Nonempty (Witness q G A w D i k z) := by
  classical
  unfold hints;rw [decide_eq_true_eq]
lemma Witness.transfer (W : Witness q G A w D i k z)
    (h : Shifted A Y r d i (i+2*k+1))
    (e : ∀ t, A i ≤ t → E (t+d) → D t ∧ w t = v (t+d)) :
    Nonempty (Witness q G Y v E (i+r) k (z+d)) := by
  have f := h i le_rfl (by omega)
  have b := h (i+2*k+1) (by omega) le_rfl
  have ph : Phantom q Y (i+r) k (z+d) := by
    refine ⟨?_,?_,?_⟩
    · rw [show i+r+2*k+1=i+2*k+1+r by omega,b];have := W.ph.lo;omega
    · rw [f];have := W.ph.hi;omega
    apply rot_inj (angle q d)
    rw [es_cov q h,map_neg,rot_ray,W.ph.vec]
  refine ⟨⟨ph,W.v,W.Y,W.a,W.δ-d,W.pv,W.list,W.wrap,?_,?_,?_,W.out⟩⟩
  · rw [W.start];omega
  · intro t l u
    rw [show W.a+1+(t-(i+r)) = W.a+1+(t-r-i) by omega,
      W.aligned (t-r) (by omega) (by omega)]
    have g := h (t-r) (by omega) (by omega);rw [sub_add_cancel] at g
    omega
  intro t l u he
  rw [f] at l
  have n := e (t-d) (by omega) (by simpa)
  rw [sub_add_cancel] at n
  rw [← n.2,W.bits _ (by omega) (by omega) n.1,show t-d+W.δ = t+(W.δ-d) by omega]

end CircleDB
end

noncomputable section
namespace CircleDB
open Real Function
variable {G : Aux} {w v : SeqB} {D E : Mask} {i j r d z q R : ℤ} {k : ℕ} {A Y : Marks}

lemma val_cov (h : Shifted A Y r d i (i+2*k+1))
    (mono : ∀ t, i ≤ t → t ≤ i+2*k+1 → A i ≤ A t)
    (e : ∀ t, A i ≤ t → (D t ↔ E (t+d)) ∧ (D t → w t = v (t+d))) (G : Aux) :
    value q G Y v E (i+r) k = value q G A w D i k := by
  apply col_cov q h
  intro j l hj hl
  apply Bool.eq_iff_iff.mpr
  rw [hit,hit]
  constructor
  · rintro ⟨u,⟨W⟩⟩
    have f : Shifted Y A (-r) (-d) (j+r) (j+r+2*l+1) := by
      intro t a b
      have p := h (t-r) (by omega) (by omega)
      rw [sub_add_cancel] at p
      rw [← sub_eq_add_neg,← sub_eq_add_neg];omega
    have a := W.transfer (v:=w) (E:=D) f (by
      intro t a b
      rw [h j hj (by omega)] at a
      have p := e (t+ -d) (by have := mono j hj (by omega);omega)
      rw [show t+ -d+d=t by omega] at p
      exact ⟨p.1.mp b,(p.2 b).symm⟩)
    rw [add_neg_cancel_right] at a
    exact ⟨_,a⟩
  rintro ⟨u,⟨W⟩⟩
  have f : Shifted A Y r d j (j+2*l+1) := fun t a b => h t (by omega) (by omega)
  exact ⟨u+d,W.transfer f (fun t a b =>
    let p := e t ((mono j hj (by omega)).trans a)
    ⟨p.1.mpr b,p.2 (p.1.mpr b)⟩)⟩

lemma ray_wrap (hq : 0 < q) (h : Wrap q (sizeK k) A) : Round (ray q A) k := by
  intro i
  change angle q (A (i+sizeK k)) = _
  rw [h,angle_turn hq];rfl
lemma ray_strict (hq : 0 < q) (h : StrictMono A) : StrictMono (ray q A) :=
  (angle_mono hq).comp h

def refColor (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) :=
  bases (ray q A) (hints q G A w allBits) k
lemma val_per (h : Wrap q d A) (ha : StrictMono A) (hp : Periodic w q) (G : Aux) (k : ℕ) :
    Periodic (refColor q G A w k) d := by
  intro i
  change value q G A w allBits (i+d+1) k = value q G A w allBits (i+1) k
  rw [show i+d+1=i+1+d by omega]
  exact val_cov (d:=q) (fun t _ _ => h t) (fun _ a _ => ha.monotone a)
    (fun t _ => ⟨Iff.rfl,fun _ => (hp t).symm⟩) G

lemma val_eq (h : ∀ t, i ≤ t → t ≤ i+2*k+1 → A t = Y t)
    (ha : ∀ t, i ≤ t → t ≤ i+2*k+1 → A i ≤ A t) (q : ℤ) (G : Aux) (w : SeqB) (D : Mask) :
    value q G A w D i k = value q G Y w D i k := by
  symm
  simpa using val_cov (q:=q) (r:=0) (d:=0) (Y:=Y) (w:=w) (v:=w) (D:=D) (E:=D)
    (by intro t a b;simpa using (h t a b).symm) ha (by simp) G

lemma Witness.change (W : Witness q G A w D i k z)
    (f : ∀ t, A i ≤ t → t ≤ z-2 → E t → D t) :
    Nonempty (Witness q G A w E i k z) :=
  ⟨{ W with bits := fun t a b e => W.bits t a b (f t a b e) }⟩

lemma hint_dec (f : ∀ t, E t → D t) (h : hints q G A w D i k = true) :
    hints q G A w E i k = true := by
  obtain ⟨z,⟨W⟩⟩ := hit.mp h
  exact hit.mpr ⟨z,W.change (fun t _ _ => f t)⟩

lemma hint_unknown (h : hints q G A w (right R) i k ≠ hints q G A w allBits i k) :
    ∃ z, R+2 < z ∧ Nonempty (Witness q G A w (right R) i k z) := by
  have f : hints q G A w allBits i k ≠ true :=
    fun e => h ((hint_dec (fun _ _ => trivial) e).trans e.symm)
  have t : hints q G A w (right R) i k = true := by grind
  obtain ⟨z,⟨W⟩⟩ := hit.mp t
  refine ⟨z,?_,⟨W⟩⟩
  by_contra! u
  exact f (hit.mpr ⟨z,W.change (by unfold right;intros;omega)⟩)

lemma phase_uni {a b : ℤ} (hq : 0 < q) (g : b-q < a) (g' : a < b+q)
    (e : uv (angle q a) = uv (angle q b)) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · have t := dt_pos (angle_mono hq h) (by rw [← angle_turn hq]; apply angle_mono hq;omega)
    rw [e,dt_self] at t;linarith
  · exact h
  have t := dt_pos (angle_mono hq h) (by rw [← angle_turn hq]; apply angle_mono hq;omega)
  rw [e,dt_self] at t;linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Function Real

structure Ready (q : ℤ) (A : Marks) (w : SeqB) (R i j : ℤ) : Prop where
  inc : ∀ t u, i ≤ t → t < u → u ≤ j → A t < A u
  rise : ∀ t, i ≤ t → t ≤ j → Rise w (A t)
  active : ∀ t, i ≤ t → t < j → Act w (A t)
  bound : A j < R
  span : A j < A i+q

variable {A Y : Marks} {i j b u t q r d z R : ℤ} {w v : SeqB} {G : Aux} {k : ℕ}
lemma Ready.le (h : Ready q A w R i j) (l : i ≤ b) (e : b ≤ t) (p : t ≤ j) : A b ≤ A t := by
  rcases e.eq_or_lt with rfl|s
  · exact le_rfl
  exact (h.inc _ _ l s p).le
lemma Ready.sub (h : Ready q A w R i j) (a : i ≤ b) (c : b ≤ t) (e : t ≤ j) :
    Ready q A w R b t := by
  have l := h.le a c e
  have m := h.le le_rfl a (by omega)
  have n := h.le (by omega) e le_rfl
  exact ⟨fun _ _ l x v => h.inc _ _ (a.trans l) x (v.trans e),
    fun _ l x => h.rise _ (a.trans l) (x.trans e),
    fun _ l x => h.active _ (a.trans l) (x.trans_le e),n.trans_lt h.bound,
    by have := h.span;omega⟩

lemma act_lit (h : Act w b) (m : Rise w u) (e : b < u)
    (p : ∀ x, b ≤ x → x ≤ u+1 → w x = v (x+d)) : Act v (b+d) := by
  obtain ⟨c,g,t⟩ := h
  have bc := g.2.2.1
  have cu := g.2.2.2 _ m e
  have f (x : ℤ) (l : b ≤ x) (a : x ≤ u) : Rise w x ↔ Rise v (x+d) := by
    unfold Rise
    rw [p x l (by omega),p (x+1) (by omega) (by omega),show x+1+d=x+d+1 by omega]
  refine ⟨c+d,⟨(f b le_rfl e.le).mp g.1,(f c bc.le cu).mp g.2.1,by omega,?_⟩,by omega⟩
  intro y a l
  by_contra! e'
  have h' := (f (y-d) (by omega) (by omega)).mpr (by simpa)
  have := g.2.2.2 _ h' (by omega)
  omega

lemma hint_ahead (h : Ready q A w R i j) (e : i+2*k+1+2 ≤ j) (G : Aux) :
    hints q G A w (right R) i k = hints q G A w allBits i k := by
  by_contra! n
  obtain ⟨z,hz,⟨W⟩⟩ := hint_unknown n
  let b := i+2*k+1
  change b+2 ≤ j at e
  have ib : i < b := by dsimp [b];omega
  have a := h.inc b (b+1) (by omega) (by omega) (by omega)
  have g := h.inc (b+1) (b+2) (by omega) (by omega) (by omega)
  have l := h.le (by omega) e le_rfl
  have r := h.bound
  have y := h.inc i b le_rfl ib (by omega)
  have x := act_lit (d:=W.δ) (v:=W.v) (h.active (b+1) (by omega) (by omega))
    (h.rise (b+2) (by omega) e) g (fun t u v =>
      W.bits _ (by omega) (by omega) (by unfold right;omega))
  have f := W.aligned b ib.le le_rfl
  have t := W.wrap W.a
  rw [W.start] at t
  apply W.list.between (i:=W.a+1+(b-i)) _ _ x
  · omega
  · rw [show W.a+1+(b-i)+1=W.a+sizeK k by dsimp [b,sizeK];omega,t]
    omega

lemma norm_before {a b z : ℝ} (hb : a < b) (hz : b < z) (h : z < a+π) :
    sz (uv a + uv z - uv b) < 1 := by
  apply near_inside hb hz h _ _ _
  · simp
  · simp
  intro e
  have f := dt_pos (hb.trans hz) h
  have t := congrArg (det (uv a)) e
  simp at t
  linarith
lemma norm_after {a b z : ℝ} (hb : a < b) (hπ : b < a+π) (hz : a+π < z)
    (he : z < b+π) : 1 < sz (uv a + uv z - uv b) := by
  have eq : uv z = -uv (z-π) := by
    simpa only [sub_add_cancel] using uv_pi (z-π)
  rw [eq,← sub_eq_add_neg,dist_uv,dp_sub',dp_uv,dp_uv]
  have p := cosine_drop (by linarith : 0 ≤ b-(z-π)) (by linarith : b-a ≤ π)
    (by linarith : b-(z-π) < b-a)
  linarith [sz_nn (uv a - uv (z-π))]

lemma phantom_fit {a b d z : ℝ} {s : Bool} {p : V} (had : a < d) (hdb : d < b)
    (hb : b < a+π) (hz : b < z) (he : z < b+π) (hp : p=uv a+uv z)
    (hn : p ≠ 0) (g : Good a d p s) (t : Bool) :
    raw t (p-uv b) = s := by
  have l := (g.2 hn).1
  rw [hp] at l ⊢
  rcases lt_trichotomy z (a+π) with f|f|f
  · have e := dt_pos ((had.trans hdb).trans hz) f
    rw [raw,if_pos (norm_before (had.trans hdb) hz f)]
    cases s <;> simp at l ⊢
    linarith
  · rw [hp,f,uv_pi,add_neg_cancel] at hn
    contradiction
  have e := dt_pos f (by linarith : z < a+π+π)
  rw [uv_pi,dt_neg'] at e
  have p' := norm_after (had.trans hdb) hb f he
  rw [raw,if_neg (by linarith),if_pos p']
  cases s <;> simp at l ⊢
  linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Real Function
variable {A Y : Marks} {i j q R : ℤ} {w : SeqB} {G : Aux} {k : ℕ}
    {f : ℤ → ℝ} {T U : Table} {s t : Bool}

def outer (f : ℤ → ℝ) (T : Table) (i : ℤ) : ℕ → Bool → Bool
| 0,t => raw t (es f i 0)
| k+1,t => chooseSign (col f T i k) (col f T (i+1) k) (os f i (k+1)) t (es f i (k+1))
lemma outer_id (f : ℤ → ℝ) (T : Table) (i : ℤ) (k : ℕ) :
    outer f T i k (T i k) = col f T i k := by cases k <;> rfl
lemma outer_changed (h : outer f T i k s ≠ outer f T i k t) :
    outer f T i k s = s ∧ outer f T i k t = t ∧ s ≠ t := by
  cases k <;> simp only [outer] at h ⊢
  · unfold raw at h ⊢;split_ifs at * <;> simp_all
  unfold chooseSign raw at h ⊢;split_ifs at * <;> simp_all

lemma b_eq {a b c : Bool} (h : a ≠ c) (g : b ≠ c) : a=b := by
  cases a <;> cases b <;> cases c <;> simp_all
lemma middle_absorb (hq : 0 < q) (h : Ready q A w R i (i+2*↑(k+1)+1))
    (l : col (ray q A) U i k = col (ray q A) T i k)
    (n : col (ray q A) U (i+1) k ≠ col (ray q A) T (i+1) k)
    {z : ℤ} (hz : R+2 < z) (v : Phantom q A (i+1) k z) :
    col (ray q A) U i (k+1) = outer (ray q A) T i (k+1) (U i (k+1)) := by
  rw [col,outer,l]
  let d := i+2*↑(k+1)
  let b := d+1
  have ht : i+1+2*k+1=d := by dsimp [d];omega
  have hd : i < d := by dsimp [d];omega
  have hb : d < b := by dsimp [b];omega
  have g := h.inc i d le_rfl hd hb.le
  have a := h.inc d b hd.le hb le_rfl
  have hb' : A b < A i + q := h.span
  have r := h.bound
  have u := v.hi
  have e := h.inc (i+1) d (by omega) (by dsimp [d];omega) hb.le
  have q' : A b < z := by change A b < R at r;omega
  have d' : z < A b + q := by omega
  have span : ray q A b < ray q A i+π := by
    unfold ray; rw [← angle_turn hq];exact angle_mono hq hb'
  have ga := angle_mono hq g
  have ab := angle_mono hq a
  have p : os (ray q A) i (k+1) = uv (ray q A i)+uv (angle q z) := by
    rw [os_first,v.vec,sub_neg_eq_add]
  by_cases hn : os (ray q A) i (k+1) = 0
  · simp [chooseSign,hn]
  have gt : Good (ray q A i) (ray q A d) (os (ray q A) i (k+1)) (col (ray q A) T i k) := by
    have hh : Inc (ray q A) i d :=
      fun t u a b c => angle_mono hq (h.inc t u a b (c.trans hb.le))
    have he : ray q A d < ray q A i+π := lt_trans ab span
    by_cases e : col (ray q A) T i k = col (ray q A) T (i+1) k
    · rw [e];exact good hh he e
    have m : col (ray q A) U i k = col (ray q A) U (i+1) k := l.trans (b_eq e n)
    rw [← l,m];exact good hh he m
  have f := phantom_fit (a:=ray q A i) (d:=ray q A d) (b:=ray q A b)
    ga ab span (angle_mono hq q') (by unfold ray; rw [← angle_turn hq];exact angle_mono hq d') p hn gt
    (U i (k+1))
  change raw _ (es (ray q A) i (k+1)) = _ at f
  simp [chooseSign,f]

lemma reduce_top (hq : 0 < q) (h : Ready q A w R i (i+2*k+1)) (G : Aux) :
    value q G A w (right R) i k =
      outer (ray q A) (hints q G A w allBits) i k (hints q G A w (right R) i k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hl := ih (i:=i) (h.sub le_rfl (by omega) (by omega))
    rw [hint_ahead h (by omega) G,outer_id] at hl
    have hm := ih (i:=i+1) (h.sub (by omega) (by omega) (by omega))
    unfold value at hl hm ⊢
    let U := hints q G A w (right R)
    let T := hints q G A w allBits
    by_cases n : col (ray q A) U (i+1) k = col (ray q A) T (i+1) k
    · unfold U T at n
      rw [col,outer,hl,n]
    have f : U (i+1) k ≠ T (i+1) k := by
      intro e
      unfold U T at e
      rw [e,outer_id] at hm; exact n hm
    obtain ⟨z,hz,⟨W⟩⟩ := hint_unknown f
    exact middle_absorb hq h hl n hz W.ph

lemma val_changed (hq : 0 < q) (h : Ready q A w R i (i+2*k+1))
    (n : value q G A w (right R) i k ≠ value q G A w allBits i k) :
    value q G A w (right R) i k = true ∧ value q G A w allBits i k = false ∧
    ∃ z, R+2 < z ∧ Phantom q A i k z := by
  rw [reduce_top hq h G] at n
  unfold value at n
  rw [← outer_id (ray q A) (hints q G A w allBits)] at n
  obtain ⟨a,b,c⟩ := outer_changed n
  obtain ⟨z,hz,⟨W⟩⟩ := hint_unknown c
  have d := hit.mpr (show ∃ z, Nonempty (Witness q G A w (right R) i k z) from ⟨z,⟨W⟩⟩)
  rw [reduce_top hq h G,a]
  unfold value
  rw [← outer_id (ray q A) (hints q G A w allBits),b]
  exact ⟨d,by grind,z,hz,W.ph⟩

lemma val_mono (hq : 0 < q) (h : Ready q A w R i (i+2*k+1)) (G : Aux)
    {S : ℤ} (hr : R ≤ S) (hs : value q G A w (right S) i k = true) :
    value q G A w (right R) i k = true := by
  have h' : Ready q A w S i (i+2*k+1) := {h with bound := h.bound.trans_le hr}
  rw [reduce_top hq h G]
  rw [reduce_top hq h' G] at hs
  by_contra! n
  obtain ⟨a,b,c⟩ := outer_changed (show _ ≠ outer (ray q A) (hints q G A w allBits) i k
    (hints q G A w (right S) i k) from fun x => n (x.trans hs))
  exact n (a.trans (hint_dec (D:=right S) (fun _ (e : _ ≤ R) => e.trans hr) (b.symm.trans hs)))

end CircleDB
end

/- Base signs for a full turn with one active mark omitted. Compare the actual
sign to the reference sign, including the zero alternating-sum case. -/
noncomputable section
namespace CircleDB
open Function Real
variable {A Y : Marks} {i j q R : ℤ} {w : SeqB} {G : Aux} {k : ℕ}
  {f : ℤ → ℝ} {T U : Table}

def firstC (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) (i : ℤ) :=
  value q G A w (right (A i + q - 2)) (i+1) k
def firstT (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) : Table :=
  fun j l => if l=k then hints q G A w (right (A (j-1)+q-2)) j k else hints q G A w allBits j l

lemma cut_col (h : ∀ j l, l ≤ k → T j l = U j l) (i : ℤ) :
    col f T i k = col f U i k := by
  induction k generalizing i with
  | zero => rw [col,col,h _ _ le_rfl]
  | succ k ih =>
    have e := ih (fun j l t => h j l (by omega))
    rw [col,col,e i,e (i+1),h _ _ le_rfl]

lemma ready_base (l : Listed w A) (a : Wrap q (sizeK k) A) (i : ℤ)
    (v : A i+q-2 ≤ R) : Ready q A w R (i+1) (i+1+2*k+1) := by
  have t := l.gap (i+1+2*k+1)
  rw [show i+1+2*k+1+1=i+sizeK k by unfold sizeK;omega,a] at t
  have g := l.gap i
  exact ⟨fun _ _ _ h _ => l.1 h,fun _ _ _ => (l.active _).rise,fun _ _ _ => l.active _,
    by omega,by omega⟩

lemma first_eq (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A) (G : Aux) :
    firstC q G A w k = bases (ray q A) (firstT q G A w k) k := by
  funext i
  unfold firstC bases
  rw [reduce_top hq (ready_base l a i le_rfl)]
  cases k with
  | zero => simp only [outer,col,firstT,if_true,add_sub_cancel_right]
  | succ k =>
    have eq : ∀ j, col (ray q A) (firstT q G A w (k+1)) j k =
        col (ray q A) (hints q G A w allBits) j k := by
      intro j;apply cut_col; intro t u h;unfold firstT;rw [if_neg (by omega)]
    rw [col,outer,eq,eq]
    simp [firstT]

lemma first_per (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q) (G : Aux) :
    Periodic (firstC q G A w k) (sizeK k) := by
  intro i
  unfold firstC
  rw [a,show i+sizeK k+1=i+1+sizeK k by omega]
  apply val_cov (d:=q) (fun t _ _ => a t) (fun _ h _ => l.1.monotone h)
  intro t _
  unfold right
  exact ⟨by omega,fun _ => (hp t).symm⟩

lemma base_slide (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : A i+q-2 ≤ R)
    (u : value q G A w (right R) (i+1) k ≠ firstC q G A w k i) :
    firstC q G A w k i = true ∧ refColor q G A w k i = false ∧
    value q G A w (right R) (i+1) k = false := by
  have h₀ := ready_base l a i le_rfl
  have e : value q G A w (right R) (i+1) k = false := by
    apply Bool.eq_false_iff.mpr
    intro g;exact u (g.trans (val_mono hq h₀ G h g).symm)
  rw [e] at u
  have f := Bool.eq_true_of_not_eq_false (Ne.symm u)
  have n : value q G A w (right R) (i+1) k = refColor q G A w k i := by
    by_contra t
    exact Bool.false_ne_true (e.symm.trans (val_changed hq (ready_base l a i h) t).1)
  exact ⟨f,n.symm.trans e,e⟩

lemma base_stable (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : A i+q-2 ≤ R)
    (u : firstC q G A w k i = refColor q G A w k i) :
    value q G A w (right R) (i+1) k = firstC q G A w k i := by
  by_contra n
  obtain ⟨x,y,-⟩ := base_slide hq l a h n
  exact Bool.false_ne_true (y.symm.trans (u.symm.trans x))

lemma base_free (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (n : firstC q G A w k i ≠ refColor q G A w k i) :
    firstC q G A w k i = true ∧ refColor q G A w k i = false ∧
    ∃ z, A i+q < z ∧ z < A (i+1)+q ∧
      os (ray q A) i (k+1) = uv (ray q A i)+uv (angle q z) := by
  obtain ⟨x,y,z,h,f⟩ := val_changed hq (ready_base l a i le_rfl) n
  exact ⟨x,y,z,by omega,f.hi,by rw [os_first,f.vec,sub_neg_eq_add]⟩

lemma base_det (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (n : firstC q G A w k i ≠ refColor q G A w k i) :
    det (uv (ray q A i)) (os (ray q A) i (k+1)) < 0 ∧
    0 < det (os (ray q A) (i+1) (k+1)) (uv (ray q A (i+1+2*↑(k+1)))) := by
  obtain ⟨-, -,z,lo,hi,e⟩ := base_free hq l a n
  have g : A (i+1) < A i+q := by rw [← a i];apply l.1;unfold sizeK;omega
  have d := dt_pos (angle_mono hq lo) (by rw [← angle_turn hq];apply angle_mono hq;omega)
  rw [angle_turn hq,uv_pi,dt_neg'] at d
  have w := ray_wrap hq a
  rw [round_step w,e,show i+1+2*↑(k+1)=i+sizeK k by unfold sizeK;omega]
  have ww : ray q A (i+sizeK k) = ray q A i + π := w i
  rw [ww,uv_pi]
  change 0 < -det (uv (ray q A i)) (uv (angle q z)) at d
  simp only [dt_add,dt_add',dt_neg',dt_neg,dt_self]
  rw [det_flip (uv (angle q z))]
  constructor <;> linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Function Real
variable {A : Marks} {i q : ℤ} {w : SeqB} {G : Aux} {k : ℕ}
  {f : ℤ → ℝ} {T : Table}

lemma free_left (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (n : firstC q G A w k (i+1) ≠ refColor q G A w k (i+1)) :
    firstC q G A w k i = false ∧ refColor q G A w k i = false := by
  have z := (base_free hq l a n).1
  have t := (base_det hq l a n).1
  have r : firstC q G A w k i = false := by
    by_contra! g
    have e := Bool.eq_true_of_not_eq_false g
    have ne : os (ray q A) (i+1) (k+1) ≠ 0 := by intro h;rw [h,dt_zero] at t;linarith
    rw [first_eq hq l a G] at z e
    have p := (round_cone (T:=firstT q G A w k) (ray_wrap hq a) (ray_strict hq l.1)
      (i+1) ne (by rw [turn_iff,add_sub_cancel_right,e,z])).1
    rw [z,if_pos rfl] at p
    linarith
  refine ⟨r,?_⟩
  by_cases h : firstC q G A w k i = refColor q G A w k i
  · exact h.symm.trans r
  exact (Bool.false_ne_true (r.symm.trans (base_free hq l a h).1)).elim

lemma free_right (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (n : firstC q G A w k i ≠ refColor q G A w k i) :
    firstC q G A w k (i+1) = true ∧ refColor q G A w k (i+1) = true := by
  have z := (base_free hq l a n).2.1
  have t := (base_det hq l a n).2
  have r : refColor q G A w k (i+1) = true := by
    by_contra! g
    have e := Bool.eq_false_iff.mpr g
    have ne : os (ray q A) (i+1) (k+1) ≠ 0 := by intro h;rw [h,dt_zero'] at t;linarith
    unfold refColor at z e
    have p := (round_cone (T:=hints q G A w allBits) (ray_wrap hq a) (ray_strict hq l.1)
      (i+1) ne (by rw [turn_iff,add_sub_cancel_right,e,z])).2
    rw [e,if_neg (by decide),dt_neg'] at p
    linarith
  refine ⟨?_,r⟩
  by_cases h : firstC q G A w k (i+1) = refColor q G A w k (i+1)
  · exact h.trans r
  exact (base_free hq l a h).1

lemma zero_all (h : Round f k) (z : os f 0 (k+1) = 0) (i : ℤ) :
    os f i (k+1) = 0 := by rw [round_phase h,z];unfold vr;split <;> simp

lemma zero_child {a b y z t : ℝ} {x : V} {s : Bool} (hab : a < b) (hy : b < y) (hz : y < z)
    (ht : z < t) (hπ : t < a+π) (v : x = -(uv y+uv t-uv z)) (h : Safe a b x s) :
    s = true := by
  have n : sz x < 1 := by rw [v,sz_neg];apply norm_before hz ht;linarith
  cases s
  · obtain ⟨u,r⟩ := safe_no h n
    rw [v,dt_neg,dt_sub,dt_add] at r
    have p := dt_dec u.le hy (by linarith)
    have f := dt_dec (by linarith : a+π/2 ≤ z) ht hπ.le
    linarith
  rfl

lemma zero_children (h : Round f (k+1)) (z : os f 0 (k+1+1) = 0)
    (l : StrictMono f) (T : Table) (i : ℤ) : col f T i k = true := by
  let y := i+2*k+2
  let b := i+2*k+1
  have hy := l (show b < y by dsimp [b,y];omega)
  have hz := l (show y < y+1 by omega)
  have ht := l (show y+1 < y+2 by omega)
  have hπ : f (y+2) < f i+π := by rw [← h i]; apply l;dsimp [y];omega
  have m := safe (k:=k) (i:=i) T (f:=f) (fun _ _ _ h _ => l h) (by
    change f b < _;linarith)
  apply zero_child (l (show i < b by dsimp [b];omega)) hy hz ht hπ _ m
  have e := zero_all h z i
  rw [os,os_last,show i+2*↑(k+1)+1=y+1 by dsimp [y];omega,
    show i+2*↑(k+1)+2=y+2 by dsimp [y];omega] at e
  rw [eq_neg_iff_add_eq_zero]
  exact (show es f i k + (uv (f y) + uv (f (y+2)) - uv (f (y+1))) =
    es f i k + uv (f y) - uv (f (y+1)) + uv (f (y+2)) by abel).trans e

lemma zero_color (h : Round f k) (z : os f 0 (k+1) = 0)
    (l : StrictMono f) (T : Table) (i : ℤ) :
    col f T i k = T i k := by
  have u : es f i k = -uv (f (i+2*k+2)) := by
    have e := zero_all h z i
    rw [os_last] at e
    exact eq_neg_of_add_eq_zero_left e
  have r : sz (es f i k) = 1 := by rw [u,sz_neg,sz_uv]
  cases k with
  | zero => exact raw_eq r
  | succ k =>
    have g := zero_children h z l T
    have n : os f i (k+1) ≠ 0 := by
      intro e
      rw [es,e,zero_sub] at u
      have t := dt_pos (l (show i+2*k.succ+1 < i+2*k.succ+2 by omega))
        (by rw [← h (i+2*k.succ+1)];apply l;omega)
      rw [neg_inj.mp u,dt_self] at t;linarith
    rw [col,g,g,chooseSign,if_pos ⟨rfl,n⟩,raw_eq r]
end CircleDB
end

noncomputable section
namespace CircleDB
open Function Real
variable {A : Marks} {i q : ℤ} {w : SeqB} {G : Aux} {k : ℕ} {D : Mask}

lemma true_hint (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (h : letterC (G (sizeK k)) A w i = true)
    (ph : Phantom q A (i+1) k (A i+q)) :
    hints q G A w D (i+1) k = true := by
  refine hit.mpr ⟨A i+q,⟨⟨ph,w,A,i,0,hp,l,a,by omega,?_,?_,h⟩⟩⟩
  · intro t _ _;rw [show i+1+(t-(i+1))=t by omega,add_zero]
  intro t _ _ _;rw [add_zero]

lemma witness_letter (W : Witness q G A w D (i+1) k (A i+q))
    (g : Game (sizeK k) (G (sizeK k)))
    (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (h : ∀ t, t ≤ A i+q-2 → D t) :
    letterC (G (sizeK k)) A w i = true := by
  have e (j : ℤ) (x : 1 ≤ j) (y : j ≤ sizeK k) :
      W.Y (W.a + j) = A (i+j)+W.δ := by
    by_cases z : j=sizeK k
    · rw [z,W.wrap,a,W.start];omega
    have b := W.aligned (i+j) (by omega) (by unfold sizeK at *;omega)
    rwa [show W.a+1+(i+j-(i+1))=W.a+j by omega] at b
  obtain ⟨p,t⟩ := marks_per a hp
  obtain ⟨p',t'⟩ := marks_per W.wrap W.pv
  rw [← W.out]
  apply g.1 (sh_per p i) (sh_per p' W.a) (sh_per t i) (sh_per t' W.a)
  · intro j x y
    unfold sh labels
    rw [show W.a+j+1=W.a+(j+1) by omega,e _ x (by omega),e _ (by omega) (by omega),
      show i+j+1=i+(j+1) by omega]
    apply code_eq (by omega)
    intro u v t
    have f := l.1.monotone (show i+1 ≤ i+j by omega)
    have b := l.1.monotone (show i+(j+1) ≤ i+sizeK k by omega)
    rw [a] at b
    rw [W.bits _ (by omega) (by omega) (h _ (by omega))]
    congr 1;omega
  intro j x y
  unfold sh trail
  rw [show W.a+j+1=W.a+(j+1) by omega,e _ (by omega) (by omega),
    show i+j+1=i+(j+1) by omega]
  have f := l.1 (show i+1 < i+(j+1) by omega)
  have b := l.1 (show i+(j+1) < i+sizeK k by omega)
  rw [a] at b
  rw [W.bits _ (by omega) (by omega) (h _ (by omega))]
  congr 1;omega

lemma zero_hint (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (g : Game (sizeK k) (G (sizeK k))) (z : os (ray q A) 0 (k+1) = 0)
    (h : ∀ t, t ≤ A i+q-2 → D t) :
    hints q G A w D (i+1) k = letterC (G (sizeK k)) A w i := by
  have p := zero_all (ray_wrap hq a) z (i+1)
  rw [os_last,show i+1+2*k+2=i+sizeK k by unfold sizeK;omega] at p
  have e := eq_neg_of_add_eq_zero_left p
  have vv : ray q A (i+sizeK k) = angle q (A i+q) := by rw [ray,a]
  rw [vv] at e
  apply Bool.eq_iff_iff.mpr
  have lo := l.1 (show i+1+2*k+1 < i+sizeK k by unfold sizeK;omega)
  have hi := l.1 (show i+1 < i+sizeK k by unfold sizeK;omega)
  have t := l.1 (show i < i+1 by omega)
  have t' := l.1 (show i < i+1+2*k+1 by omega)
  rw [a] at lo hi
  constructor
  · intro b
    obtain ⟨y,⟨W⟩⟩ := hit.mp b
    have y' := phase_uni hq (a:=y) (b:=A i+q) (by have := W.ph.lo;omega)
      (by have := W.ph.hi;omega) (neg_inj.mp (W.ph.vec.symm.trans e))
    subst y
    exact witness_letter W g l a hp h
  intro b
  exact true_hint l a hp b ⟨lo,by omega,e⟩

lemma zero_values (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (g : Game (sizeK k) (G (sizeK k))) (z : os (ray q A) 0 (k+1) = 0)
    (i : ℤ) : firstC q G A w k i = letterC (G (sizeK k)) A w i ∧
    refColor q G A w k i = letterC (G (sizeK k)) A w i := by
  rw [first_eq hq l a G]
  unfold refColor bases
  rw [zero_color (ray_wrap hq a) z (ray_strict hq l.1),
    zero_color (ray_wrap hq a) z (ray_strict hq l.1)]
  simp only [firstT,ite_true,add_sub_cancel_right]
  exact ⟨zero_hint hq l a hp g z (fun _ u => u),zero_hint hq l a hp g z (fun _ _ => trivial)⟩

end CircleDB
end

/- Appending the last visible rise. Control how a sign can change at this extra point. -/
noncomputable section
namespace CircleDB
open Function Real
variable {A : Marks} {i q R t z : ℤ} {w : SeqB} {G : Aux} {k : ℕ} {l m s : Bool}

def attach (A : Marks) (i : ℤ) (k : ℕ) (t : ℤ) : Marks :=
  fun j => if j=i+sizeK k+1 then t else A j
def extC (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) (i R t : ℤ) :=
  value q G (attach A i k t) w (right R) (i+1) (k+1)
def Longer (q : ℤ) (A : Marks) (w : SeqB) (i R t : ℤ) :=
  A i+q < t ∧ t < A (i+1)+q ∧ t < R ∧ Rise w t

lemma attach_old {j : ℤ} (p : j ≤ i+sizeK k) : attach A i k t j = A j := by
  unfold attach;rw [if_neg (by omega)]
lemma attach_new (A : Marks) (i : ℤ) (k : ℕ) (t : ℤ) :
    attach A i k t (i+sizeK k+1) = t := by simp [attach]

lemma ready_more (l : Listed w A) (a : Wrap q (sizeK k) A) (h : Longer q A w i R t) :
    Ready q (attach A i k t) w R (i+1) (i+1+2*↑(k+1)+1) := by
  rw [show i+1+2*↑(k+1)+1=i+sizeK k+1 by unfold sizeK;omega]
  obtain ⟨u,v,x,y⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b c p e z
    rw [attach_old (by omega)]
    rcases z.eq_or_lt with rfl|r
    · rw [attach_new];have g := l.1.monotone (show b ≤ i+sizeK k by omega); rw [a] at g;omega
    rw [attach_old (by omega)];exact l.1 e
  · intro b p e
    rcases e.eq_or_lt with rfl|r
    · rw [attach_new];exact y
    rw [attach_old (by omega)];exact (l.active _).rise
  · intro b p e;rw [attach_old (by omega)];exact l.active _
  · rw [attach_new];exact x
  rw [attach_new,attach_old (by unfold sizeK;omega)]
  exact v

lemma os_attach (q : ℤ) (A : Marks) (i : ℤ) (k : ℕ) (t : ℤ) :
    os (ray q (attach A i k t)) (i+1) (k+1) = os (ray q A) (i+1) (k+1) := by
  have v : Shifted A (attach A i k t) 0 0 (i+1) (i+1+2*↑(k+1)) := by
    intro u _ b;rw [add_zero,add_zero,attach_old (by unfold sizeK;omega)]
  have z (v : V) : rotate (angle q 0) v = v := by ext <;> simp [angle,rotate,uv,dp,det]
  simpa only [z,add_zero] using os_cov q v

lemma ext_choice (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (G : Aux) :
    extC q G A w k i R t =
      chooseSign (refColor q G A w k i) (refColor q G A w k (i+1))
        (os (ray q A) (i+1) (k+1)) (hints q G (attach A i k t) w (right R) (i+1) (k+1))
        (os (ray q A) (i+1) (k+1)-uv (angle q t)) := by
  have e (j : ℤ) (f : j ≤ i+1+1) :
      value q G A w allBits j k = value q G (attach A i k t) w allBits j k := by
    apply val_eq _ (fun _ g _ => l.1.monotone g)
    intro b p u;exact (attach_old (by unfold sizeK;omega)).symm
  have v := e (i+1) (by omega)
  have u := e (i+1+1) le_rfl
  unfold value at v u
  unfold extC
  rw [reduce_top hq (ready_more l a h),outer,← v,← u,es,os_attach,
    show i+1+2*↑(k+1)+1=i+sizeK k+1 by unfold sizeK;omega,show ray q (attach A i k t) (i+sizeK k+1)=angle q t by rw [ray,attach_new]]
  rfl

lemma ref_good (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (e : refColor q G A w k i = refColor q G A w k (i+1)) :
    Good (ray q A (i+1)) (ray q A (i+sizeK k)) (os (ray q A) (i+1) (k+1))
      (refColor q G A w k (i+1)) := by
  rw [show i+sizeK k=i+1+2*↑(k+1) by unfold sizeK;omega]
  apply good (fun _ _ _ h _ => ray_strict hq l.1 h) _ e
  rw [← ray_wrap hq a (i+1)]
  apply ray_strict hq l.1;omega

lemma ext_force (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (e : refColor q G A w k i ≠ refColor q G A w k (i+1)) :
    extC q G A w k i R t = refColor q G A w k i := by
  rw [ext_choice hq l a h];simp [chooseSign,e]
lemma ext_zero (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (G : Aux) (z : os (ray q A) 0 (k+1) = 0) :
    extC q G A w k i R t = refColor q G A w k i := by
  rw [ext_choice hq l a h];simp [chooseSign,zero_all (ray_wrap hq a) z]

lemma ext_next_free (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t)
    (n : firstC q G A w k (i+1) ≠ refColor q G A w k (i+1)) :
    extC q G A w k i R t = false := by
  obtain ⟨-, -,z,lo,hi,e⟩ := base_free hq l a n
  have g := (free_left hq l a n).2
  have f : A (i+1+1) ≤ A i+q := by rw [← a i];apply l.1.monotone;unfold sizeK;omega
  have p := h.1
  have r := h.2.1
  have d : 1 < sz (uv (ray q A (i+1))+uv (angle q z)-uv (angle q t)) := by
    apply norm_after
    · exact angle_mono hq (lt_trans (l.1 (by omega)) (lt_of_le_of_lt f p))
    · unfold ray;rw [← angle_turn hq];exact angle_mono hq r
    · unfold ray;rw [← angle_turn hq];exact angle_mono hq lo
    rw [← angle_turn hq];apply angle_mono hq;omega
  rw [ext_choice hq l a h,g,e]
  simp [chooseSign,raw,d,not_lt.mpr d.le]

end CircleDB
end

noncomputable section
namespace CircleDB
open Function Real
variable {A : Marks} {i q R S t u : ℤ} {w : SeqB} {G : Aux} {k : ℕ}

lemma extension_phantom (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t)
    (e : refColor q G A w k i = false) (b : refColor q G A w k (i+1) = false)
    (n : extC q G A w k i R t ≠ value q G (attach A i k t) w allBits (i+1) (k+1)) : False := by
  obtain ⟨-, -,z,hz,g⟩ := val_changed hq (ready_more l a h) n
  have r := ref_good hq l a (e.trans b.symm)
  rw [b] at r
  have p := g.vec
  rw [es,os_attach,show i+1+2*↑(k+1)+1=i+sizeK k+1 by unfold sizeK;omega,
    show ray q (attach A i k t) (i+sizeK k+1) = angle q t by rw [ray,attach_new]] at p
  have tz : t < z := by have := h.2.2.1;omega
  have u : z < A (i+1)+q := by
    have m := g.hi;rw [attach_old (by unfold sizeK;omega)] at m;exact m
  have j : ray q A (i+1) < ray q A (i+sizeK k) := ray_strict hq l.1 (by unfold sizeK;omega)
  have y : ray q A (i+sizeK k) < angle q t := by rw [ray,a];exact angle_mono hq h.1
  have zt := dt_pos (angle_mono hq tz) (by
    rw [← angle_turn hq]; apply angle_mono hq
    have := (angle_mono hq).lt_iff_lt.mp (j.trans y);omega)
  have s : 0 < det (os (ray q A) (i+1) (k+1)) (uv (angle q t)) := by
    rw [sub_eq_iff_eq_add.mp p,dt_add',dt_neg',dt_self,det_flip (uv (angle q z))];linarith
  have ne : os (ray q A) (i+1) (k+1) ≠ 0 := by intro e;rw [e,dt_zero'] at s;linarith
  have c : InCone (ray q A (i+1)) (ray q A (i+sizeK k)) (-os (ray q A) (i+1) (k+1)) := r.2 ne
  have d := (c.widen le_rfl j y.le (by unfold ray; rw [← angle_turn hq];exact angle_mono hq h.2.1)).2
  rw [dt_neg'] at d;linarith

lemma extension_move (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (g : Longer q A w i S u) (hr : R ≤ S) (d : t ≤ u)
    (n : extC q G A w k i R t ≠ refColor q G A w k i) :
    extC q G A w k i S u = !refColor q G A w k (i+1) := by
  have e : refColor q G A w k i = refColor q G A w k (i+1) := by
    by_contra x;exact n (ext_force hq l a h x)
  rcases d.eq_or_lt with rfl|d
  · cases m : refColor q G A w k (i+1)
    · rw [m] at e
      have b : extC q G A w k i R t = value q G (attach A i k t) w allBits (i+1) (k+1) :=
        Classical.byContradiction (extension_phantom hq l a h e m)
      have c : extC q G A w k i S t = value q G (attach A i k t) w allBits (i+1) (k+1) :=
        Classical.byContradiction (extension_phantom hq l a g e m)
      rw [c,← b]
      rw [e] at n;exact Bool.eq_true_of_not_eq_false n
    · rw [m] at e
      rw [e] at n
      exact Bool.eq_false_iff.mpr (fun x => n (val_mono hq (ready_more l a h) G hr x))
  rw [ext_choice hq l a h] at n
  rw [ext_choice hq l a g]
  apply lerp (a:=ray q A (i+1)) (b:=ray q A (i+sizeK k)) _ _ _ (angle_mono hq d) _ n
  · exact fun e => ref_good hq l a e
  · apply ray_strict hq l.1;unfold sizeK;omega
  · rw [ray,a];exact angle_mono hq h.1
  unfold ray;rw [← angle_turn hq]; exact angle_mono hq g.2.1

lemma ext_tail (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (h : Longer q A w i R t) (g : Longer q A w i S u) (hr : R ≤ S) (d : t ≤ u)
    (n : extC q G A w k i R t ≠ firstC q G A w k i) :
    extC q G A w k i S u = !firstC q G A w k (i+1) := by
  by_cases f : firstC q G A w k i = refColor q G A w k i
  · by_cases b : firstC q G A w k (i+1) = refColor q G A w k (i+1)
    · rw [b]
      exact extension_move hq l a h g hr d (f ▸ n)
    rw [ext_next_free hq l a g b,(base_free hq l a b).1];rfl
  have e := (base_free hq l a f).2.1
  obtain ⟨x,y⟩ := free_right hq l a f
  rw [ext_force hq l a g (G:=G) (by simp [e,y]),e,x]
  rfl

end CircleDB
end

/- Sweep the window across an interval between consecutive active marks. -/
noncomputable section
namespace CircleDB
open Function
variable {A : Marks} {B H F : SeqB} {s t i j q m : ℤ} {w : SeqB}

def Along (A : Marks) (B H : SeqB) :=
  ∀ i, H (A i+1) = B i ∧ ∀ s t, A i < s → s ≤ t → t ≤ A (i+1) →
    H s ≠ B i → H t = B (i+1)
def stepB (A : Marks) (F : SeqB) (i : ℤ) := tr (A (i+1)) (F i)
lemma step_def (l : Listed w A) :
    Turn (stepB A F) (i+1) ↔ Defect F (i+1) := by
  unfold Turn stepB Defect
  rw [add_sub_cancel_right,tr_diff (l.par (i+1)),← tr_not,ne_eq,tr_eq_iff]
  cases F i <;> cases F (i+1) <;> decide

lemma along_turn (a : Along A B H) (u : Turn H s) (is : A i+1 < s) (si : s ≤ A (i+1)+1) :
    H (s-1) = B i ∧ H s = B (i+1) ∧ Turn B (i+1) := by
  have step (b t : ℤ) (h : A i < b) (hb : b ≤ t) (ht : t ≤ A (i+1)+1) (n : H b ≠ B i) :
      H t = B (i+1) := by
    by_cases e : t=A (i+1)+1
    · rw [e];exact (a _).1
    exact (a i).2 b t h hb (by omega) n
  have e : H (s-1) = B i := by
    by_contra! n
    exact u ((step (s-1) (s-1) (by omega) le_rfl (by omega) n).trans
        (step (s-1) s (by omega) (by omega) si n).symm)
  have f : H s ≠ B i := fun g => u (e.trans g.symm)
  have g := step s s (by omega) le_rfl si f
  refine ⟨e,g,?_⟩
  unfold Turn;rw [add_sub_cancel_right]
  exact fun d => f (g.trans d.symm)

lemma along_unique (a : Along A B H) (u : Turn H s) (v : Turn H t)
    (h : A i+1 < s) (g : t ≤ A (i+1)+1) (e : s < t) : False := by
  obtain ⟨_,p,n⟩ := along_turn a u h (by omega)
  obtain ⟨q,_,_⟩ := along_turn a v (by omega) g
  unfold Turn at n
  rw [add_sub_cancel_right] at n
  exact n (q.symm.trans ((a i).2 s (t-1) (by omega) (by omega) (by omega)
    (fun f => n (f.symm.trans p))))

lemma along_one (l : Listed w A) (h : Wrap q m A) (hm : 0 < m)
    (a : Along A (stepB A F) H) (u : One (twist F) m) (p : Anti H q) :
    One H q := by
  intro s t st ts v x
  obtain ⟨i,b,c⟩ := locate l.1 (s-1)
  obtain ⟨j,d,e⟩ := locate l.1 (t-1)
  have ij : i ≤ j := by
    by_contra! g
    have := l.1.monotone (show j+1 ≤ i by omega);omega
  have ji : j ≤ i+m := by
    by_contra! f
    have y := l.1.monotone (show i+1+m ≤ j by omega)
    rw [h] at y;omega
  by_cases eq : i=j
  · subst j;exact along_unique a v x (i:=i) (by omega) (by omega) st
  by_cases r : j=i+m
  · exact along_unique a x (p.turn v) (i:=j) (by omega)
      (by rw [r,show i+m+1=i+1+m by omega,h];omega) ts
  have f := (along_turn a v (i:=i) (by omega) (by omega)).2.2
  have g := (along_turn a x (i:=j) (by omega) (by omega)).2.2
  exact u (i:=i+1) (j:=j+1) (by omega) (by omega)
    (turn_iff.mpr ((step_def l).mp f)) (turn_iff.mpr ((step_def l).mp g))

lemma fixed_turn (l : Listed w A)
    (f : ∀ i s, A i < s → s ≤ A (i+1) → H s = stepB A F i)
    (t : Turn H s) : ∃ i, s = A i+1 ∧ Defect F i := by
  obtain ⟨i,b,c⟩ := locate l.1 s
  have g := f _ _ b c
  have e : s=A i+1 := by
    by_contra! h
    exact t ((f i (s-1) (by omega) (by omega)).trans g.symm)
  refine ⟨i,e,?_⟩
  have v := l.1 (show i-1 < i by omega)
  have d := f (i-1) (s-1) (by omega) (by rw [sub_add_cancel];omega)
  have k : Turn (stepB A F) (i-1+1) := by
    rw [sub_add_cancel];unfold Turn;rw [← d,← g];exact t
  have a := (step_def l).mp k
  simpa using a

lemma fixed_echo {C : SeqB} (l : Listed w A)
    (f : ∀ i s, A i < s → s ≤ A (i+1) → twist C s = stepB A F i)
    (t : ∀ ⦃i j⦄, Defect F i → Defect F j → Periodic w (A j-A i)) : Echo w C := by
  intro i j x y
  obtain ⟨s,e,u⟩ := fixed_turn l f (turn_iff.mpr x)
  obtain ⟨r,g,v⟩ := fixed_turn l f (turn_iff.mpr y)
  rw [g,e,add_sub_add_right_eq_sub]
  exact t u v
end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {A : Marks} {i q R S : ℤ} {w C : SeqB} {G : Aux} {k : ℕ} {x y : Bool}

def View (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) (i R : ℤ) (x : Bool) :=
  (x = value q G A w (right R) (i+1) k ∧ (∀ u, Rise w u → u < R → u ≤ A i+q)) ∨
  ∃ t, Longer q A w i R t ∧ (∀ u, Rise w u → u < R → u ≤ t) ∧ x = extC q G A w k i R t

lemma View.first (v : View q G A w k i (A i+q-2) x) : x=firstC q G A w k i := by
  rcases v with ⟨e,-⟩|⟨t,⟨l,-,u,-⟩,-⟩
  · exact e
  omega

lemma View.slide (hq : 0 < q) (l : Listed w A) (a : Wrap q (sizeK k) A)
    (b : A i+q-2 ≤ R) (r : R ≤ S)
    (v : View q G A w k i R x) (u : View q G A w k i S y)
    (n : x ≠ firstC q G A w k i) : y = !firstC q G A w k (i+1) := by
  rcases v with ⟨rfl,-⟩|⟨t,h,-,rfl⟩
  · obtain ⟨f,g,e⟩ := base_slide hq l a b n
    have h : firstC q G A w k i ≠ refColor q G A w k i := by rw [f,g];decide
    obtain ⟨p,t⟩ := free_right hq l a h
    rw [p,Bool.not_true]
    rcases u with ⟨rfl,-⟩|⟨z,d,-,rfl⟩
    · apply Bool.eq_false_iff.mpr
      intro z;exact Bool.false_ne_true (e.symm.trans (val_mono hq (ready_base l a i b) G r z))
    rw [ext_force hq l a d (G:=G) (by simp [g,t])]
    exact g
  rcases u with ⟨-,g⟩|⟨z,d,f,rfl⟩
  · exact ((not_lt.mpr (g t h.2.2.2 (h.2.2.1.trans_le r))) h.1).elim
  exact ext_tail hq l a h d r (f t h.2.2.2 (h.2.2.1.trans_le r)) n

def Sweep (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (k : ℕ) (C : SeqB) :=
  ∀ i s, A i < s → s ≤ A (i+1) →
    View q G A w k i (s+q-3) (tr (A (i+1)) (twist C s))

lemma Sweep.along (v : Sweep q G A w k C) (hq : 0 < q) (l : Listed w A)
    (a : Wrap q (sizeK k) A) :
    Along A (stepB A (firstC q G A w k)) (twist C) := by
  intro i
  have u := l.gap i
  constructor
  · have x := v i (A i+1) (by omega) (by omega)
    rw [show A i+1+q-3=A i+q-2 by omega] at x
    simpa only [stepB,tr_inv] using congrArg (tr (A (i+1))) x.first
  intro s t g d f n
  have b : tr (A (i+1)) (twist C s) ≠ firstC q G A w k i := by
    intro e;apply n;simpa only [stepB,tr_inv] using congrArg (tr (A (i+1))) e
  have r := View.slide hq l a (R:=s+q-3) (S:=t+q-3) (by omega) (by omega)
    (v i s g (d.trans f)) (v i t (g.trans_le d) f) b
  unfold stepB
  rw [tr_diff (l.par (i+1)).symm]
  simpa only [tr_inv,tr_not] using congrArg (tr (A (i+1))) r

lemma Sweep.echo (v : Sweep q G A w k C) (hq : 0 < q) (ho : q%2=1)
    (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (g : Game (sizeK k) (G (sizeK k))) (hc : Periodic C q) : Echo w C := by
  by_cases z : os (ray q A) 0 (k+1) = 0
  · apply fixed_echo (F:=letterC (G (sizeK k)) A w) l _
      (fun _ _ x y => letter_echo g l a hp x y)
    intro i s e f
    obtain ⟨r,b⟩ := zero_values hq l a hp g z i
    have t : tr (A (i+1)) (twist C s) = letterC (G (sizeK k)) A w i := by
      rcases v i s e f with ⟨x,-⟩|⟨t,h,-,x⟩
      · rw [x,base_stable hq l a (by omega) (r.trans b.symm),r]
      rw [x,ext_zero hq l a h G z,b]
    simpa only [stepB,tr_inv] using congrArg (tr (A (i+1))) t
  apply echo_one hq hp hc
  apply along_one l a (by unfold sizeK;omega) (v.along hq l a) _ (anti_twist ho hc)
  have f := first_per l a hp G
  rw [first_eq hq l a G] at f ⊢
  exact one_round (ray_wrap hq a) (ray_strict hq l.1) z f

end CircleDB
end

/- A frame records the first and last rises in a window. A span enumerates
its active marks strictly before the last rise, whose activity may be unknown. -/
noncomputable section
namespace CircleDB
open Function
variable {q r s t a b c d e i j n m R : ℤ} {A Y : Marks} {w v : SeqB}

def Frame (w : SeqB) (s R r t : ℤ) : Prop :=
  s ≤ r ∧ r ≤ t ∧ t < R ∧ Rise w r ∧ Rise w t ∧
  (∀ x, Rise w x → s ≤ x → r ≤ x) ∧ (∀ x, Rise w x → x < R → x ≤ t)

structure Span (w : SeqB) (s t : ℤ) (A : Marks) (i n : ℤ) : Prop where
  inc : ∀ j k, i ≤ j → j < k → k < i+n → A j < A k
  bound : ∀ j, i ≤ j → j < i+n → s ≤ A j ∧ A j ≤ t
  hit : ∀ x, s ≤ x → x < t → (Act w x ↔ ∃ j, i ≤ j ∧ j < i+n ∧ A j=x)

def SameBits (w v : SeqB) (s R d : ℤ) := ∀ t, s ≤ t → t ≤ R → w t = v (t+d)
lemma SameBits.rev (h : SameBits w v s R d) : SameBits v w (s+d) (R+d) (-d) := by
  intro u a b
  have f := h (u-d) (by omega) (by omega)
  rw [sub_add_cancel] at f
  simpa [sub_eq_add_neg] using f.symm
lemma SameBits.rise (h : SameBits w v s R d) (l : s ≤ a) (u : a < R) :
    Rise w a ↔ Rise v (a+d) := by
  unfold Rise;rw [h _ l u.le,h (a+1) (by omega) (by omega),show a+1+d=a+d+1 by omega]
lemma SameBits.active (h : SameBits w v s R d) (t' : Rise w t) (u : t < R)
    (l : s ≤ a) (b : a < t) : Act w a ↔ Act v (a+d) := by
  constructor
  · exact fun g => act_lit g t' b (fun _ x y => h _ (by omega) (by omega))
  intro g
  have f := act_lit (d:= -d) (v:=w) g ((h.rise (l.trans b.le) u).mp t')
    (by omega) (fun _ x y => h.rev _ (by omega) (by omega))
  simpa using f

lemma frames_eq (h : SameBits w v s R d) (f : Frame w s R r t)
    (g : Frame v (s+d) (R+d) b c) : b = r+d ∧ c = t+d := by
  obtain ⟨hr,ht,u,x,y,m,M⟩ := f
  obtain ⟨hb,hc,u',x',y',m',M'⟩ := g
  have p := m' (r+d) ((h.rise hr (by omega)).mp x) (by omega)
  have a := M' (t+d) ((h.rise (by omega) u).mp y) (by omega)
  have b := m _ ((h.rev.rise hb (by omega)).mp x') (by omega)
  have c := M _ ((h.rev.rise (by omega) u').mp y') (by omega)
  omega

lemma span_compare (x : Span w s t A i n) (y : Span v (s+d) (t+d) Y j m)
    (g : ∀ z, s ≤ z → z < t → (Act w z ↔ Act v (z+d))) :
    ∀ a : ℤ, 0 ≤ a → a < n → a < m → Y (j+a) = A (i+a)+d := by
  have main : ∀ a : ℤ, 0 ≤ a → a ≤ n → a ≤ m →
      ∀ k : ℤ, 0 ≤ k → k < a → Y (j+k) = A (i+k)+d := by
    intro a ha
    induction a, ha using Int.leInduction with
    | base => intros;omega
    | succ a ha ih =>
      intro e f k hk u
      have prev := ih (by omega) (by omega)
      by_cases h : k < a
      · exact prev k hk h
      have z : k=a := by omega
      subst k
      obtain ⟨p,q⟩ := x.bound (i+a) (by omega) (by omega)
      obtain ⟨b,c⟩ := y.bound (j+a) (by omega) (by omega)
      rcases lt_trichotomy (Y (j+a)) (A (i+a)+d) with l|e|l
      · have m : Act v (Y (j+a)) :=
          (y.hit _ b (by omega)).mpr ⟨_,by omega,by omega,rfl⟩
        have m' := (g (Y (j+a)-d) (by omega) (by omega)).mpr (by simpa)
        obtain ⟨r,b',e',n⟩ := (x.hit _ (by omega) (by omega)).mp m'
        have h : r < i+a := by
          by_contra! ne
          rcases ne.eq_or_lt with rfl|ne'
          · omega
          have := x.inc _ _ (by omega) ne' e';omega
        have o := prev (r-i) (by omega) (by omega)
        rw [show i+(r-i)=r by omega] at o
        have := y.inc (j+(r-i)) (j+a) (by omega) (by omega) (by omega);omega
      · exact e
      have m : Act w (A (i+a)) :=
        (x.hit _ p (by omega)).mpr ⟨_,by omega,by omega,rfl⟩
      have m' := (g _ p (by omega)).mp m
      obtain ⟨r,b',e',n⟩ := (y.hit _ (by omega) (by omega)).mp m'
      have h : r < j+a := by
        by_contra! ne
        rcases ne.eq_or_lt with rfl|ne'
        · omega
        have := y.inc _ _ (by omega) ne' e';omega
      have o := prev (r-j) (by omega) (by omega)
      rw [show j+(r-j)=r by omega] at o
      have := x.inc (i+(r-j)) (i+a) (by omega) (by omega) (by omega);omega
  intro a e f k;exact main (a+1) (by omega) (by omega) (by omega) a e (by omega)

lemma span_le (x : Span w s t A i n) (y : Span v (s+d) (t+d) Y j m)
    (g : ∀ z, s ≤ z → z < t → (Act w z ↔ Act v (z+d)))
    (hm : 0 ≤ m) : n ≤ m+1 := by
  by_contra! l
  obtain ⟨a,b⟩ := x.bound (i+m) (by omega) (by omega)
  have h := x.inc (i+m) (i+m+1) (by omega) (by omega) (by omega)
  have z := (x.bound (i+m+1) (by omega) (by omega)).2
  have e : Act w (A (i+m)) := (x.hit _ a (by omega)).mpr ⟨_,by omega,by omega,rfl⟩
  obtain ⟨r,u,f,o⟩ := (y.hit _ (by omega) (by omega)).mp ((g _ a (by omega)).mp e)
  have p := span_compare x y g (r-j) (by omega) (by omega) (by omega)
  rw [show j+(r-j)=r by omega] at p
  have := x.inc (i+(r-j)) (i+m) (by omega) (by omega) (by omega);omega

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q r s t a b c d i j : ℤ} {A Y : Marks} {w v x y : SeqB} {G : Aux}
  {n m : ℕ} {simple : Bool}

def paint (q : ℤ) (G : Aux) (A : Marks) (w : SeqB) (i R : ℤ) : ℕ → Bool
| 0 => true
| k+1 => value q G A w (right R) i k

lemma paint_cov (h : SameBits w v s a d)
    (f : Frame w s a r t) (p : Span w s t A i (2*n))
    (g : Frame v (s+d) (a+d) (r+d) (t+d)) (u : Span v (s+d) (t+d) Y j (2*m))
    (q : ℤ) (G : Aux) :
    paint q G Y v j (a+d) m = paint q G A w i a n := by
  have e := fun z (l : s ≤ z) (b : z < t) => h.active f.2.2.2.2.1 f.2.2.1 l b
  have d' := span_le p u e (by omega)
  have r' := span_le u (d:= -d) (A:=Y) (Y:=A) (j:=i) (n:=2*m) (m:=2*n)
    (by simpa using p) (fun z a b => h.rev.active g.2.2.2.2.1 g.2.2.1 a b) (by omega)
  have eq : m=n := by omega
  subst m
  cases n with
  | zero => rfl
  | succ k =>
    rw [paint,paint]
    have sm : Shifted A Y (j-i) d i (i+2*k+1) := by
      intro b l a
      have z := span_compare p u e (b-i) (by omega) (by omega) (by omega)
      rwa [show j+(b-i)=b+(j-i) by omega,show i+(b-i)=b by omega] at z
    have mn : ∀ t, i ≤ t → t ≤ i+2*k+1 → A i ≤ A t := by
      intro z a b;rcases a.eq_or_lt with rfl|c
      · exact le_rfl
      exact (p.inc _ _ le_rfl c (by omega)).le
    have co := val_cov (q:=q) (D:=right a) (E:=right (a+d)) (v:=v) (w:=w) sm mn
      (fun u b => ⟨by unfold right;omega,fun z => h _ ((p.bound i le_rfl (by omega)).1.trans b) z⟩) G
    rwa [show i+(j-i)=j by omega] at co

def Presented (q : ℤ) (G : Aux) (x : SeqB) (b : Bool) : Prop :=
  ∃ (w : SeqB) (s r t i : ℤ) (A : Marks) (n : ℕ),
    Seen (q-2) x (sh w (s-1)) ∧ Frame w s (s+q-3) r t ∧ Span w s t A i (2*n) ∧
    b = tr (r-s) (paint q G A w i (s+q-3) n)

lemma same_seen (h : Seen (q-2) x (sh w (s-1))) (g : Seen (q-2) x (sh v (a-1))) :
    SameBits w v s (s+q-3) (a-s) := by
  intro t b c
  have e := (h (t-s+1) (by omega) (by omega)).symm.trans (g _ (by omega) (by omega))
  unfold sh at e
  rwa [show s-1+(t-s+1)=t by omega,show a-1+(t-s+1)=t+(a-s) by omega] at e

lemma unique_presented {f g : Bool} (h : Presented q G x f) (l : Presented q G x g) : f=g := by
  obtain ⟨w,s,r,t,i,A,n,u,v₁,x₁,rfl⟩ := h
  obtain ⟨v,a,b,c,j,Y,m,z,v₂,x₂,rfl⟩ := l
  have e := same_seen u z
  have p : Frame v (s+(a-s)) (s+q-3+(a-s)) b c := by
    rwa [show s+(a-s)=a by omega,show s+q-3+(a-s)=a+q-3 by omega]
  obtain ⟨rfl,rfl⟩ := frames_eq e v₁ p
  have co := paint_cov e v₁ x₁ p (Y:=Y) (j:=j) (m:=m) (by rwa [show s+(a-s)=a by omega]) q G
  rw [show s+q-3+(a-s)=a+q-3 by omega] at co
  rw [show r+(a-s)-a=r-s by omega,co]

lemma present_seen {f : Bool} (e : Seen (q-2) x y) (h : Presented q G x f) : Presented q G y f := by
  obtain ⟨w,s,r,t,i,A,n,u,p,b,g⟩ := h
  exact ⟨w,s,r,t,i,A,n,fun t l d => (e t l d).symm.trans (u t l d),p,b,g⟩

def Flat (q : ℤ) (x : SeqB) (d : ℤ) : Prop :=
  0 ≤ d ∧ d ≤ q-2 ∧ ∀ t, 1 ≤ t → t ≤ q-2 → (x t = true ↔ t ≤ d)
lemma flat_seen (e : Seen (q-2) x y) (h : Flat q x d) : Flat q y d :=
  ⟨h.1,h.2.1,fun t l u => by rw [← e t l u];exact h.2.2 t l u⟩
lemma flat_unique (h : Flat q x d) (g : Flat q x c) : d=c := by
  obtain ⟨a,b,t⟩ := h
  obtain ⟨l,r,w⟩ := g
  rcases lt_trichotomy d c with h|h|h
  · have := (t c (by omega) r).mp ((w c (by omega) r).mpr le_rfl);omega
  · exact h
  have := (w d (by omega) b).mp ((t d (by omega) b).mpr le_rfl);omega
lemma flat_blank (h : Flat q x d) {f : Bool} (g : Presented q G x f) : False := by
  obtain ⟨w,s,r,t,i,A,n,u,⟨l,r',t',a,-⟩,b,g⟩ := g
  have e := u (r-s+1) (by omega) (by omega)
  have z := u (r-s+2) (by omega) (by omega)
  unfold sh at e z
  rw [show s-1+(r-s+1)=r by omega,a.1] at e
  rw [show s-1+(r-s+2)=r+1 by omega,a.2] at z
  have k := (h.2.2 _ (by omega) (by omega)).mp z
  have y := (h.2.2 (r-s+1) (by omega) (by omega)).mpr (by omega)
  rw [e] at y;contradiction

def color (simple : Bool) (q : ℤ) (G : Aux) (x : SeqB) : Bool := by
  classical
  exact decide (Presented q G x true ∨ ∃ d, Flat q x d ∧ tr d (!simple)=true)

lemma color_local (q : ℤ) (G : Aux) (e : Seen (q-2) x y) (simple : Bool) :
    color simple q G x = color simple q G y := by
  classical
  have u : Seen (q-2) y x := fun t a b => (e t a b).symm
  apply Bool.eq_iff_iff.mpr
  unfold color
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨Or.imp (present_seen e) (fun ⟨t,f,g⟩ => ⟨t,flat_seen e f,g⟩),
    Or.imp (present_seen u) (fun ⟨t,f,g⟩ => ⟨t,flat_seen u f,g⟩)⟩
lemma color_hit {b : Bool} (h : Presented q G x b) (simple : Bool) : color simple q G x = b := by
  classical
  apply Bool.eq_iff_iff.mpr
  unfold color;rw [decide_eq_true_eq]
  exact ⟨fun v => v.elim (fun f => unique_presented h f)
    (fun ⟨_,u,_⟩ => (flat_blank u h).elim),fun e => Or.inl (e ▸ h)⟩
lemma color_flat (h : Flat q x d) (G : Aux) (simple : Bool) : color simple q G x = tr d (!simple) := by
  classical
  apply Bool.eq_iff_iff.mpr
  unfold color;rw [decide_eq_true_eq]
  exact ⟨fun v => v.elim (fun f => (flat_blank h f).elim)
    (fun ⟨_,u,g⟩ => (flat_unique u h) ▸ g),fun e => Or.inr ⟨_,h,e⟩⟩

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {A : Marks} {q s r t i R u : ℤ} {k : ℕ} {w : SeqB} {G : Aux}

def windows (simple : Bool) (q : ℤ) (G : Aux) (w : SeqB) (s : ℤ) :=
  color simple q G (sh w (s-1))
lemma windows_per (hp : Periodic w q) (simple : Bool) (G : Aux) :
    Periodic (windows simple q G w) q := by
  intro i;unfold windows;rw [show i+q-1=i-1+q by omega,sh_same hp]
lemma window_eval (f : Frame w s (s+q-3) r t) {n : ℕ} (b : Span w s t A i (2*n))
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr r (paint q G A w i (s+q-3) n) := by
  have p : Presented q G (sh w (s-1)) (tr (r-s) (paint q G A w i (s+q-3) n)) :=
    ⟨w,s,r,t,i,A,n,fun _ _ _ => rfl,f,b,rfl⟩
  unfold twist windows
  rw [color_hit p,← tr_add,show s+(r-s)=r by omega]

lemma choose_frame (e : Rise w u) (g : s ≤ u) (b : u < R) :
    ∃ r t, Frame w s R r t := by
  obtain ⟨r,p,l,m,k⟩ := get_first e g
  obtain ⟨t,y,z,n,x⟩ := get_last e (show u ≤ R-1 by omega)
  exact ⟨r,t,p,l.trans y,by omega,m,n,k,fun i g h => x _ g (by omega)⟩

lemma frame_par (l : Listed w A) (e : A i < s) (f : s ≤ A (i+1))
    (p : Frame w s R r t) : r%2=A (i+1)%2 := by
  obtain ⟨g,_,_,m,_,k,_⟩ := p
  have b := (l.active (i+1)).rise
  exact even_chain m b (k _ b f) (fun _ h u => l.between (e.trans_le (g.trans h)) u)

lemma base_span (l : Listed w A) (a : Wrap q (sizeK k) A)
    (e : A i < s) (f : s ≤ A (i+1)) (p : Frame w s (s+q-3) r t)
    (b : t ≤ A i+q) : Span w s t A (i+1) (2*↑(k+1)) := by
  refine ⟨fun _ _ _ h _ => l.1 h,?_,?_⟩
  · intro j u v
    refine ⟨f.trans (l.1.monotone u),?_⟩
    apply p.2.2.2.2.2.2 _ (l.active j).rise
    have h := l.1.monotone (show j+1 ≤ i+sizeK k by unfold sizeK;omega)
    rw [a] at h
    have := l.gap j;omega
  intro y g h
  constructor
  · intro z
    obtain ⟨j,rfl⟩ := (l.2 _).mp z
    have t := l.1.lt_iff_lt.mp (e.trans_le g)
    have u := l.1.lt_iff_lt.mp (show A j < A (i+sizeK k) by rw [a];omega)
    exact ⟨j,by omega,by unfold sizeK at u;omega,rfl⟩
  rintro ⟨j,_,_,rfl⟩;exact l.active _

lemma extended_span (l : Listed w A) (a : Wrap q (sizeK k) A)
    (e : A i < s) (f : s ≤ A (i+1)) (p : Frame w s (s+q-3) r t)
    (b : A i+q < t) : Span w s t (attach A i k t) (i+1) (2*↑(k+1+1)) := by
  have g := p.2.2.1
  have M : i+1 + 2*↑(k+1+1) = i+sizeK k+1+1 := by unfold sizeK;omega
  have h : Longer q A w i (s+q-3) t := ⟨b,by omega,g,p.2.2.2.2.1⟩
  have q' := ready_more l a h
  rw [show i+1+2*↑(k+1)+1=i+sizeK k+1 by unfold sizeK;omega] at q'
  refine ⟨fun _ _ a e v => q'.inc _ _ a e (by omega),?_,?_⟩
  · intro j u v
    have r := q'.le le_rfl u (by omega)
    have m := q'.le u (by omega) le_rfl
    rw [attach_old (by unfold sizeK;omega)] at r
    rw [attach_new] at m
    exact ⟨f.trans r,m⟩
  intro y v z
  constructor
  · intro r
    obtain ⟨j,rfl⟩ := (l.2 _).mp r
    have m := l.1.lt_iff_lt.mp (e.trans_le v)
    have u := l.1.lt_iff_lt.mp (show A j < A (i+1+sizeK k) by rw [a];omega)
    exact ⟨j,by omega,by omega,attach_old (by omega)⟩
  rintro ⟨j,u,j',rfl⟩
  apply q'.active _ u
  by_contra! n
  have s : j=i+sizeK k+1 := by omega
  rw [s,attach_new] at z;omega

lemma window_sweep (l : Listed w A) (a : Wrap q (sizeK k) A) (simple : Bool) (G : Aux) :
    Sweep q G A w k (windows simple q G w) := by
  intro i s e f
  have h := l.1.monotone (show i+1+1 ≤ i+sizeK k by unfold sizeK;omega)
  rw [a] at h
  have := l.gap (i+1)
  obtain ⟨r,t,p⟩ := choose_frame (l.active (i+1)).rise f (show A (i+1) < s+q-3 by omega)
  have b := frame_par l e f p
  have u := p.2.2.2.2.2.2
  by_cases m : t ≤ A i+q
  · rw [window_eval p (base_span l a e f p m),tr_par b,tr_inv]
    exact Or.inl ⟨rfl,fun y a c => (u y a c).trans m⟩
  have g := p.2.2.1
  rw [window_eval p (extended_span l a e f p (lt_of_not_ge m)),tr_par b,tr_inv]
  exact Or.inr ⟨t,⟨by omega,by omega,g,p.2.2.2.2.1⟩,u,rfl⟩

lemma many_echo (l : Listed w A) (a : Wrap q (sizeK k) A) (hp : Periodic w q)
    (hq : 0 < q) (ho : q%2=1) (g : Game (sizeK k) (G (sizeK k))) (simple : Bool) :
    Echo w (windows simple q G w) :=
  (window_sweep l a simple G).echo hq ho l a hp g (windows_per hp simple G)

end CircleDB
end

/- Small numbers of active marks. The simple-graph rule allows a special
exception when a word has a constant prefix of length q - 1 up to rotation. -/
noncomputable section
namespace CircleDB
open Function Real
variable {q a s t h : ℤ} {w C H : SeqB} {G : Aux} {simple : Bool}

def Arc (H : SeqB) (a q : ℤ) : Prop := ∀ s t, a < s → s ≤ t → t ≤ a+q →
  H s ≠ H (a+1) → H t ≠ H (a+1)
lemma arc_echo (hp : Periodic w q) (hq : 0 < q) (ho : q%2=1)
    (cp : Periodic C q) (g : Arc (twist C) a q) : Echo w C := by
  let H := twist C
  have f : H (a+q+1) ≠ H (a+1) := by
    unfold H
    rw [show a+q+1=a+1+q by omega,anti_twist ho cp (a+1)]
    simp
  have step (s t : ℤ) (h : a < s) (u : s ≤ t) (p : t ≤ a+q+1)
      (n : H s ≠ H (a+1)) : H t ≠ H (a+1) := by
    by_cases e : t = a+q+1
    · rw [e];exact f
    exact g s t h u (by omega) n
  have left (s : ℤ) (l : a+1 < s) (r : s ≤ a+q+1) (d : Defect C s) : H (s-1) = H (a+1) := by
    have t : H (s-1) ≠ H s := turn_iff.mpr d
    by_contra! e
    exact t (b_eq e (step (s-1) s (by omega) (by omega) r e))
  have ord (s t : ℤ) (l : a+1 < s) (r : t ≤ a+q+1) (d : Defect C s) (u : Defect C t) :
      t ≤ s := by
    by_contra! h
    have n : H s ≠ H (a+1) :=
      fun e => (turn_iff.mpr d) ((left s l (by omega) d).trans e.symm)
    exact step s (t-1) (by omega) (by omega) (by omega) n (left t (by omega) r u)
  have f (s : ℤ) (d : Defect C s) :
      ∃ i, a+1 < i ∧ i ≤ a+q+1 ∧ Defect C i ∧ Periodic w (i-s) := by
    let x := s-a-2
    have b := Int.emod_nonneg x hq.ne'
    have t := Int.emod_lt_of_pos x hq
    refine ⟨a+2+x%q,by omega,by omega,?_,?_⟩
    · have e : a+2+x%q = s+(-(x/q))*q := by rw [Int.emod_def];dsimp [x];ring
      rw [e];apply def_shift _ d;simpa using cp.int_mul (-(x/q))
    have e : a+2+x%q-s = (-(x/q))*q := by rw [Int.emod_def];dsimp [x];ring
    rw [e];simpa using hp.int_mul (-(x/q))
  intro i j h₁ h₂
  obtain ⟨s,l,r,d,p⟩ := f i h₁
  obtain ⟨t,u,b,e,v⟩ := f j h₂
  have y : s=t := by
    rcases lt_trichotomy s t with h|h|h
    · exact (not_lt.mpr (ord s t l b d e) h).elim
    · exact h
    exact (not_lt.mpr (ord t s u r e d) h).elim
  rw [show j-i=(s-i)-(t-j) by omega]
  exact p.sub_period v

def pairList (a b : ℤ) : Marks := fun i => if i=0 then a else b
def pairV (q : ℤ) (G : Aux) (w : SeqB) (a b R : ℤ) :=
  value q G (pairList a b) w (right R) 0 0
lemma pair_ready {a b R : ℤ} (g : Act w a) (v : Rise w b) (l : a < b)
    (r : b < R) (x : b < a+q) : Ready q (pairList a b) w R 0 (0+2*↑(0:ℕ)+1) := by
  simp only [Nat.cast_zero,mul_zero,add_zero,zero_add]
  refine ⟨?_,?_,?_,by simpa [pairList],by simpa [pairList]⟩
  · intro i j h e t;rw [show i=0 by omega,show j=1 by omega];simpa [pairList]
  · intro i e t;rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact g.rise
    exact v
  intro i h t;rw [show i=0 by omega];exact g

lemma pair_decr {b c R S : ℤ} (hq : 0 < q) (g : Act w a) (v : Rise w b)
    (l : a < b) (r : b < R) (t : b ≤ c) (h : c < a+q) (z : R ≤ S)
    (e : pairV q G w a b R = false) : pairV q G w a c S = false := by
  rcases t.eq_or_lt with rfl|t
  · exact Bool.eq_false_iff.mpr (fun x => Bool.false_ne_true (e.symm.trans
      (val_mono hq (pair_ready g v l r h) G z x)))
  have drop := cosine_drop (by linarith [angle_mono hq l] : 0 ≤ angle q b-angle q a)
    (by have m := angle_mono hq h;rw [angle_turn hq] at m;linarith : angle q c-angle q a ≤ π)
    (by linarith [angle_mono hq t])
  let P (a b : ℤ) := uv (angle q a) - uv (angle q b)
  have f (x : ℤ) (s : ℤ) : fit (pairV q G w a x s) (P a x) := by
    simpa [pairV,value,col,es,os,ray,pairList,P] using
      (raw_fit (hints q G (pairList a x) w (right s) 0 0) (P a x))
  have x := f b R
  have y := f c S
  apply Bool.eq_false_iff.mpr
  intro h'
  rw [e,fit_no] at x
  rw [h',fit_yes] at y
  unfold P at x y
  rw [sz_sub,sz_uv,sz_uv,dp_uv] at x y
  linarith

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q i a s t r z : ℤ} {A : Marks} {w : SeqB} {G : Aux} {simple : Bool}
lemma no_span (h : ∀ u, s ≤ u → u < t → ¬ Act w u) :
    Span w s t (pairList s t) 0 (2*↑(0:ℕ)) := by
  refine ⟨by intros;omega,by intros;omega,?_⟩
  intro u b g
  exact ⟨fun v => (h _ b g v).elim,by rintro ⟨j,l,r,_⟩;omega⟩

lemma only_first (l : Listed w A) (h : Wrap q 1 A) (e : A i < s)
    (f : s ≤ A i+q) (p : Frame w s (s+q-3) r t) (b : t ≤ A i+q)
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (A i+q) true := by
  have k := frame_par l e (by rw [h];exact f) p
  rw [h] at k
  have n : ∀ u, s ≤ u → u < t → ¬ Act w u :=
    fun _ a c => l.between (e.trans_le a) (by rw [h];omega)
  rw [window_eval p (no_span n),tr_par k];rfl

lemma only_pair (l : Listed w A) (h : Wrap q 1 A) (e : A i < s)
    (f : s ≤ A i+q) (p : Frame w s (s+q-3) r t) (b : A i+q < t)
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (A i+q) (pairV q G w (A i+q) t (s+q-3)) := by
  have k := frame_par l e (by rw [h];exact f) p
  rw [h] at k
  have m := p.2.2.1
  have x : Span w s t (pairList (A i+q) t) 0 (2*↑(1:ℕ)) := by
    refine ⟨?_,?_,?_⟩
    · intro u v z d y
      rw [show u=0 by omega,show v=1 by omega];exact b
    · intro u v d
      rcases show u=0 ∨ u=1 by omega with rfl|rfl <;> simp [pairList] <;> omega
    intro u v d
    constructor
    · intro j
      have t : u = A i+q := by
        rcases lt_trichotomy u (A i+q) with n|n|n
        · exact (l.between (e.trans_le v) (by rw [h];exact n) j).elim
        · exact n
        exact (l.between (i:=i+1) (t:=u) (by rw [h];exact n) (by rw [h,h];omega) j).elim
      exact ⟨0,by omega,by omega,t.symm⟩
    rintro ⟨j,u',x',rfl⟩
    rcases show j=0 ∨ j=1 by omega with rfl|rfl
    · change Act w (A i+q); rw [← h];exact l.active _
    exact (lt_irrefl _ d).elim
  rw [window_eval p x,tr_par k];rfl

lemma only_visible (l : Listed w A) (h : Wrap q 1 A)
    (extra : ∃ y, A i < y ∧ y < A i+q ∧ Rise w y)
    (e : A i+1 < s) (f : s ≤ A i+q) : ∃ r t, Frame w s (s+q-3) r t := by
  have r := (l.active (i+1)).rise
  rw [h] at r
  obtain ⟨y,b,c,g⟩ := extra
  have u := g.sep r c
  have t := (l.active i).sep g b
  by_cases a : s ≤ y
  · exact choose_frame g a (by omega)
  exact choose_frame r f (by omega)

lemma hold_pair (l : Listed w A) (h : Wrap q 1 A) (hp : Periodic w q)
    (e : A i < s) (f : s ≤ A i+q) (p : Frame w s (s+q-3) r t)
    (b : A i+q < t) (simple : Bool) (G : Aux) :
    twist (windows simple q G w) (A i+1) = tr (A i+q) true := by
  have u := p.2.2.1
  have y := (rise_add hp.neg _).mpr p.2.2.2.2.1
  obtain ⟨r',t',p'⟩ := choose_frame y (show A i+1 ≤ t+ -q by omega)
    (show t+ -q < A i+1+q-3 by omega)
  have := p'.2.2.1
  exact only_first l h (by omega) (by omega) p' (by omega) simple G

lemma only_extra (l : Listed w A) (h : Wrap q 1 A) (hp : Periodic w q)
    (hq : 0 < q) (ho : q%2=1)
    (extra : ∃ y, A i < y ∧ y < A i+q ∧ Rise w y) (simple : Bool) (G : Aux) :
    Echo w (windows simple q G w) := by
  apply arc_echo hp hq ho (windows_per hp simple G) (a:=A i)
  intro s t a b c n m
  have x : A i+1 < s := by
    by_contra! no;exact n (by rw [show s=A i+1 by omega])
  obtain ⟨u,v,p⟩ := only_visible l h extra x (b.trans c)
  obtain ⟨d,f,g⟩ := only_visible l h extra (x.trans_le b) c
  by_cases z : v ≤ A i+q
  · apply n
    rw [only_first l h a (b.trans c) p z]
    by_cases y : f ≤ A i+q
    · exact (only_first l h (a.trans_le b) c g y simple G).symm.trans m
    exact (hold_pair l h hp (a.trans_le b) c g (lt_of_not_ge y) simple G).symm
  have j := hold_pair l h hp a (b.trans c) p (lt_of_not_ge z) simple G
  rw [j,only_pair l h a (b.trans c) p (lt_of_not_ge z)] at n
  have y := g.2.2.2.2.2.2 v p.2.2.2.2.1 (by have := p.2.2.1;omega)
  rw [j,only_pair l h (a.trans_le b) c g (by omega),tr_eq_iff] at m
  have act := l.active (i+1)
  rw [h] at act
  have d := pair_decr hq act p.2.2.2.2.1 (lt_of_not_ge z) p.2.2.1 y
    (by have := g.2.2.1;omega) (by omega : s+q-3 ≤ t+q-3)
    (G:=G) (Bool.eq_false_iff.mpr (fun e => n (by rw [e])))
  exact Bool.false_ne_true (d.symm.trans m)

end CircleDB
end

noncomputable section
namespace CircleDB
open Function
variable {q a p s i : ℤ} {A : Marks} {w H : SeqB} {G : Aux} {simple : Bool}

def Run (w : SeqB) (a q p : ℤ) :=
  a+1 ≤ p ∧ p < a+q ∧ ∀ t, a < t → t ≤ a+q → (w t = true ↔ t ≤ p)
def Rare (q : ℤ) (w C : SeqB) :=
  (∃ s b, ∀ t : ℤ, 0 ≤ t → t < q-1 → w (s+t) = b) ∧
  ∃ a, ∀ s, a+4 ≤ s → s ≤ a+q → twist C s = twist C (a+q)

lemma find_run (hq : 3 ≤ q) (hp : Periodic w q) (g : Rise w a)
    (n : ¬∃ y, a < y ∧ y < a+q ∧ Rise w y) : ∃ p, Run w a q p := by
  obtain ⟨p,l,r,b,m⟩ := get_last (P:=fun t => w t = true) g.2 (show a+1 ≤ a+q by omega)
  have u : p < a+q := by
    by_contra! h;rw [show p=a+q by omega,hp,g.1] at b;contradiction
  refine ⟨p,l,u,?_⟩
  intro t x y
  refine ⟨fun e => m t e y,?_⟩
  intro f
  by_contra v
  obtain ⟨k,d,h,z,j⟩ := transition (H:=w) f (fun p => v (p.trans b))
  rw [b] at j
  exact n ⟨k-1,by omega,by omega,Bool.eq_false_iff.mpr (fun e => z (e.trans j.symm)),
    by rw [sub_add_cancel,j]⟩

lemma run_rare (g : Run w a q p) (h : p=a+1 ∨ p=a+q-1) :
    ∃ s b, ∀ t : ℤ, 0 ≤ t → t < q-1 → w (s+t) = b := by
  rcases h with h|h
  · refine ⟨a+2,false,fun t l r => Bool.eq_false_iff.mpr ?_⟩
    intro e;have := (g.2.2 _ (by omega) (by omega)).mp e;omega
  exact ⟨a+1,true,fun t l r => (g.2.2 _ (by omega) (by omega)).mpr (by omega)⟩

lemma run_visible (g : Run w a q p) (u : a < s) (v : s ≤ a+3)
    (d : ℤ) (l : 0 ≤ d) (r : d ≤ q-2)
    (z : ∀ t : ℤ, 1 ≤ t → t ≤ q-2 → (s-1+t ≤ p ↔ t ≤ d))
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (s+d) (!simple) := by
  have h : Flat q (sh w (s-1)) d := by
    refine ⟨l,r,?_⟩
    intro t f a
    exact (g.2.2 _ (by omega) (by omega)).trans (z t f a)
  unfold twist windows;rw [color_flat h, tr_add]

lemma run_middle (g : Run w a q p) (u : a < s) (v : s ≤ a+3)
    (m : s-1 ≤ p) (m' : p-s+1 ≤ q-2)
    (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (p+1) (!simple) := by
  rw [run_visible g u v (p-s+1) (by omega) m' (by intros;omega),show s+(p-s+1)=p+1 by omega]

lemma run_late (l : Listed w A) (h : Wrap q 1 A) (hp : Periodic w q)
    (n : ¬∃ y, A i < y ∧ y < A i+q ∧ Rise w y)
    (x : A i+4 ≤ s) (y : s ≤ A i+q) (simple : Bool) (G : Aux) :
    twist (windows simple q G w) s = tr (A i+q) true := by
  have r := (l.active (i+1)).rise
  rw [h] at r
  obtain ⟨b,t,f⟩ := choose_frame r y (show A i+q < s+q-3 by omega)
  by_cases u : t ≤ A i+q
  · exact only_first l h (by omega) y f u simple G
  have v := f.2.2.1
  exact (n ⟨t+ -q,by omega,by omega,(rise_add hp.neg _).mpr f.2.2.2.2.1⟩).elim

lemma tail_arc {x : Bool} (u : H (a+2) = H (a+1) ∨ H (a+2)=x)
    (v : H (a+3) = x ∨ (H (a+3) = H (a+1) ∧ H (a+2)=H (a+1)))
    (t : ∀ i, a+4 ≤ i → i ≤ a+q → H i = x) : Arc H a q := by
  intro s b f d c n e
  have q' : x=H (a+1) := by
    by_cases b' : a+4 ≤ b
    · exact (t _ b' c).symm.trans e
    have l : a+1 < s := by by_contra! g;exact n (by rw [show s=a+1 by omega])
    by_cases j : s=b
    · exact (n (j ▸ e)).elim
    have hs : s=a+2 := by omega
    have hb : b=a+3 := by omega
    rw [hs] at n
    rw [hb] at e
    rcases v with w|w
    · exact w.symm.trans e
    exact (n w.2).elim
  by_cases g : a+4 ≤ s
  · exact n ((t _ g (by omega)).trans q')
  rcases show s=a+1 ∨ s=a+2 ∨ s=a+3 by omega with p|p|p
  · rw [p] at n;contradiction
  · rw [p] at n;exact n (u.elim id (fun e => e.trans q'))
  rw [p] at n
  exact n (v.elim (fun e => e.trans q') And.left)

lemma run_arc (g : Run w a q p) (hq : 5 ≤ q) (ho : q%2=1)
    (n : simple = false ∨ (a+2 ≤ p ∧ p ≤ a+q-2))
    (late : ∀ t, a+4 ≤ t → t ≤ a+q →
        twist (windows simple q G w) t = tr (a+q) true) :
    Arc (twist (windows simple q G w)) a q := by
  obtain ⟨u,v⟩ := And.intro g.1 g.2.1
  have e := run_middle (s:=a+2) g (by omega) (by omega) (by omega) (by omega) simple G
  apply tail_arc _ _ late
  · rw [e]
    by_cases y : p ≤ a+q-2
    · left;rw [run_middle g (by omega) (by omega) (by omega) (by omega)]
    have x : simple=false := by grind
    right;rw [x,show p+1=a+q by omega];rfl
  by_cases y : p=a+1
  · have x : simple=false := by grind
    left;rw [run_visible g (by omega) (by omega) 0 (by omega) (by omega) (by intros;omega),x]
    exact tr_par (by omega) true
  rw [run_middle (s:=a+3) g (by omega) (by omega) (by omega) (by omega),e]
  by_cases m : p ≤ a+q-2
  · right;rw [run_middle g (by omega) (by omega) (by omega) (by omega)];simp
  have x : simple=false := by grind
  left;rw [x,show p+1=a+q by omega];rfl

end CircleDB
end

/- Complete the induction using the looped version of the rule at smaller odd lengths. -/
noncomputable section
namespace CircleDB
open Function
variable {q i : ℤ} {A : Marks} {w C : SeqB} {G : Aux} {simple : Bool}
def RuleOK (simple : Bool) (q : ℤ) (G : Aux) (w : SeqB) :=
  Echo w (windows simple q G w) ∨ simple = true ∧ Rare q w (windows simple q G w)

lemma one_mark (l : Listed w A) (a : Wrap q 1 A) (hp : Periodic w q)
    (hq : 5 ≤ q) (ho : q%2=1) (simple : Bool) (G : Aux) : RuleOK simple q G w := by
  by_cases h : ∃ y, A 0 < y ∧ y < A 0+q ∧ Rise w y
  · exact Or.inl (only_extra l a hp (by omega) ho h simple G)
  obtain ⟨p,r⟩ := find_run (by omega : 3 ≤ q) hp (l.active 0).rise h
  have late := fun t => run_late (s:=t) l a hp h (simple:=simple) (G:=G)
  by_cases e : simple = false ∨ (A 0+2 ≤ p ∧ p ≤ A 0+q-2)
  · exact Or.inl (arc_echo hp (by omega) ho (windows_per hp simple G) (run_arc r hq ho e late))
  have b := r.1
  have c := r.2.1
  refine Or.inr ⟨Bool.eq_true_of_not_eq_false (fun t => e (Or.inl t)),run_rare r (by
    by_contra! n;apply e;right;omega),A 0,?_⟩
  intro s u f
  exact (late s u f).trans (late _ (by omega) le_rfl).symm

lemma no_rises (hp : Periodic w q) (hq : 0 < q) (h : ¬∃ a, Rise w a) (i j : ℤ) :
    Periodic w (j-i) := by
  have z : ∀ a b, w a = false → w b = true → False := by
    intro a b g e
    let t := a+(b-a)%q
    have x : a ≤ t := by dsimp [t];have := Int.emod_nonneg (b-a) hq.ne';omega
    have y : w t = true := by
      rw [show t = b-((b-a)/q)*q by dsimp [t];rw [Int.emod_def];ring]
      simpa using (hp.sub_int_mul_eq (x:=b) ((b-a)/q)).trans e
    obtain ⟨u,_,_,v,k⟩ := transition (H:=w) x (by rw [g,y];decide)
    rw [y] at k
    exact h ⟨u-1,Bool.eq_false_iff.mpr (fun d => v (d.trans k.symm)),by rw [sub_add_cancel,k]⟩
  intro b
  cases s : w (b+(j-i)) <;> cases t : w b
  · rfl
  · exact (z _ _ s t).elim
  · exact (z _ _ t s).elim
  rfl

def Smaller (q : ℤ) (G : Aux) := ∀ d, 0 < d → d < q → d%2=1 → Game d (G d)
lemma rule (hp : Periodic w q) (hq : 5 ≤ q) (ho : q%2=1) (g : Smaller q G)
    (simple : Bool) : RuleOK simple q G w := by
  by_cases e : ∃ a, Rise w a
  · obtain ⟨a,h⟩ := e
    obtain ⟨A,l⟩ := listed_exists hp (by omega) (act_exists hp (by omega) ho a h)
    obtain ⟨m,v,b,p,d⟩ := l.wrap hp (by omega) ho
    by_cases j : m=1
    · subst m;exact one_mark l v hp hq ho simple G
    let k := ((m-3)/2).toNat
    have u : m=sizeK k := by dsimp [sizeK,k];omega
    rw [u] at v b p d
    exact Or.inl (many_echo l v hp (by omega) ho (g _ b (by omega) p) simple)
  exact Or.inl (fun i j _ _ => no_rises hp (by omega) e i j)

lemma from_windows (h : Echo w (windows false q G w)) :
    Echo w (fun i => color false q G (sh w i)) := by
  intro i j a b
  have f (k : ℤ) (u : Defect (fun i => color false q G (sh w i)) k) :
      Defect (windows false q G w) (k+1) := by
    simpa [Defect,windows] using u
  simpa using h (f _ a) (f _ b)
lemma loop_three : Loop 3 (fun x => x 1) := by
  refine ⟨fun _ _ _ _ h => h _ (by omega) (by omega),?_⟩
  intro w hp i j a b
  let v := sh w i
  have pv := sh_per hp i
  have e : v 0 = v 1 := by
    simpa [v,sh,Defect] using a
  have f : v (j-i) = v (j-i+1) := by
    simp only [Defect,sh,sub_add_cancel] at b
    unfold v sh;rw [show i+(j-i)=j by omega,show i+(j-i+1)=j+1 by omega];exact b
  have m : Periodic v (j-i) := by
    have tv : ∀ t, v (t%3)=v t := mod_per pv
    have k := tv (j-i)
    have l := tv (j-i+1)
    rw [← k,← l] at f
    intro t
    rw [← tv (t+(j-i)),← tv t]
    have r : (j-i)%3=0 ∨ (j-i)%3=1 ∨ (j-i)%3=2 := by omega
    rcases r with g|g|g
    · rw [show (t+(j-i))%3=t%3 by omega]
    · rw [g,show (j-i+1)%3=2 by omega] at f
      have := e.trans f
      have all (t : ℤ) : v (t%3)=v 2 := by
        rcases show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega with h|h|h <;> rw [h] <;> assumption
      rw [all,all]
    · rw [g,show (j-i+1)%3=0 by omega] at f
      have all (t : ℤ) : v (t%3)=v 0 := by
        rcases show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega with h|h|h <;> rw [h]
        · exact e.symm
        exact f
      rw [all,all]
  intro t
  have z := m (t-i)
  unfold v sh at z
  rwa [← add_assoc,show i+(t-i)=t by omega] at z

lemma game_stack {q : ℤ} (hq : 0 < q) (ho : q%2=1) : ∃ L, Loop q L := by
  classical
  by_cases l : q < 5
  · rcases show q=1 ∨ q=3 by omega with rfl|rfl
    · exact ⟨fun _ => true, fun _ _ _ _ _ => rfl,fun w hp i j _ _ => div_per hp (one_dvd _)⟩
    exact ⟨_,loop_three⟩
  have games : ∀ d, ∃ g, 0 < d → d < q → d%2=1 → Game d g := by
    intro d
    by_cases p : 0<d ∧ d<q ∧ d%2=1
    · obtain ⟨g,e⟩ := aux_games p.1 p.2.2
        (fun s hs ht he => game_stack hs he)
      exact ⟨g,fun _ _ _ => e⟩
    exact ⟨fun _ _ => true,by grind⟩
  choose G g using games
  refine ⟨color false q G,fun _ _ _ _ h => color_local _ _ h _,?_⟩
  intro w hp
  rcases rule hp (by omega) ho g false with h|h
  · exact from_windows h
  exact (Bool.false_ne_true h.1).elim
termination_by q.toNat
decreasing_by omega

lemma smaller_exists (q : ℤ) : ∃ G, Smaller q G := by
  classical
  have e : ∀ d, ∃ g, 0 < d → d < q → d%2=1 → Game d g := by
    intro d
    by_cases p : 0<d ∧ d<q ∧ d%2=1
    · obtain ⟨g,f⟩ := aux_games p.1 p.2.2 (fun _ a _ b => game_stack a b)
      exact ⟨g,fun _ _ _ => f⟩
    exact ⟨fun _ _ => true,by grind⟩
  choose G g using e
  exact ⟨G,g⟩

end CircleDB
end

/- Pass from integer-indexed windows to finite de Bruijn words. The two constant
vertices can be added because the cut avoids all their nonconstant neighbors. -/
noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

abbrev Vtx (m : ℕ) := Fin m → Bool
def pre (x : Vtx (m+1)) : Vtx m := fun i => x i.castSucc
def post (x : Vtx (m+1)) : Vtx m := fun i => x i.succ
lemma pre_rot (x : Vtx (m+1)) : pre (DeBruijnOddRuns.rotate (m+1) x) = post x := by
  funext i
  exact (shifts_rotate x i.val (by have := i.isLt;omega)).symm
lemma link {x y : Vtx (m+1)} (h : shiftsTo x y) : post x = pre y := by
  funext i
  exact h i.val (by have := i.isLt;omega)

def pad (x : Vtx m) : SeqB :=
  fun i => if h : 1 ≤ i ∧ i ≤ m then x ⟨(i-1).toNat,by omega⟩ else false
def hue (G : Aux) (x : Vtx m) := color true (↑m+2) G (pad x)
lemma pad_at (x : Vtx m) (t : ℤ) (a : 1 ≤ t) (b : t ≤ m) :
    pad x t = x ⟨(t-1).toNat, by omega⟩ := dif_pos ⟨a,b⟩

/-- Both orientations of a single jump give the same color. -/
lemma hue_jump (x : Vtx m) (b : Bool) (d : ℤ) (l : 1 ≤ d) (r : d < m)
    (v : ∀ i : Fin m, x i = if (i.val : ℤ) < d then b else !b) (G : Aux) :
    hue G x = tr d false := by
  have e : ∀ t : ℤ, 1 ≤ t → t ≤ (↑m+2)-2 → pad x t = if t ≤ d then b else !b := by
    intro t a u
    rw [pad_at _ _ a (by omega),v]
    simp only
    split <;> split <;> first | rfl | omega
  cases b with
  | true =>
    have flat : Flat (↑m+2) (pad x) d := by
      refine ⟨by omega,by omega,fun i a z => ?_⟩
      rw [e i a z];simp
    exact color_flat flat G true
  | false =>
    have y (i : ℤ) (h : Rise (pad x) i) (a : 1 ≤ i) (u : i < 1+(↑m+2)-3) : i=d := by
      obtain ⟨u₁,u₂⟩ := h
      rw [e _ a (by omega)] at u₁
      rw [e _ (by omega) (by omega)] at u₂
      split at u₁ <;> split at u₂ <;> first | contradiction | omega
    have rise : Rise (pad x) d := by
      constructor
      · rw [e _ l (by omega),if_pos le_rfl]
      rw [e _ (by omega) (by omega),if_neg (by omega)];rfl
    have f : Frame (pad x) 1 (1+(↑m+2)-3) d d := by
      refine ⟨l,le_rfl,by omega,rise,rise,?_,?_⟩
      · intro i h a;by_contra! p;have := y i h a (by omega);omega
      intro i h a;by_contra! p;have := y i h (by omega) a;omega
    have z : ∀ u, 1 ≤ u → u < d → ¬Act (pad x) u := by
      intro u a g h
      have := y u h.rise a (by omega);omega
    refine color_hit (b:=tr d false) (G:=G) (q:=↑m+2) (x:=pad x) ?_ true
    refine ⟨pad x,1,d,d,0,pairList 1 d,0,?_,f,no_span z,?_⟩
    · intro t _ _;simp [sh]
    change tr d false = tr (d-1) true
    unfold tr
    split <;> split <;> first | rfl | omega

end CircleDB
end

noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

def ArcOK (G : Aux) (x : Vtx (m+1)) : Prop :=
  (∃ b, x = fun _ => b) ∨ (hue G (pre x) = false ∧ hue G (post x) = true)

def chosen (G : Aux) (m : ℕ) : Finset (Vtx (m+1)) := by
  classical
  exact Finset.univ.filter (ArcOK G)

lemma chosen_mem (x : Vtx (m+1)) : x ∈ chosen G m ↔ ArcOK G x := by
  classical
  simp [chosen]

lemma into_constant (x : Vtx (m+1)) (b : Bool) (hm : 2 ≤ m)
    (s : post x = fun _ => b) (t : hue G (pre x) = false) (u : hue G (post x) = true) : False := by
  by_cases h : x ⟨0,by omega⟩ = b
  · have p : pre x = post x := by
      rw [s]
      funext i
      change x i.castSucc = b
      by_cases z : i.val = 0
      · rwa [show i.castSucc = ⟨0,by omega⟩ from Fin.ext z]
      have e := congrFun s ⟨i.val-1, by omega⟩
      exact (congrArg x (show i.castSucc = (⟨i.val-1, by omega⟩ : Fin m).succ from
        Fin.ext (by simp only [Fin.val_castSucc,Fin.val_succ];omega))).trans e
    rw [p,u] at t; contradiction
  have z := hue_jump (pre x) (!b) 1 le_rfl (by omega) (by
    intro i
    change x i.castSucc = _
    split
    · rename_i a
      rw [show i.castSucc = ⟨0,by omega⟩ from Fin.ext (by simp;omega)]
      exact (show ∀ b c : Bool, b ≠ c → b = !c by decide) _ _ h
    rename_i a
    rw [Bool.not_not]
    exact (congrArg x (show i.castSucc = (⟨i.val-1, by omega⟩ : Fin m).succ from
      Fin.ext (by simp only [Fin.val_castSucc,Fin.val_succ];omega))).trans (congrFun s _)) G
  rw [t] at z
  exact Bool.false_ne_true z

lemma out_constant (x : Vtx (m+1)) (b : Bool) (hm : 2 ≤ m) (ho : m%2=1)
    (s : pre x = fun _ => b) (t : hue G (pre x) = false) (u : hue G (post x) = true) : False := by
  by_cases h : x (Fin.last m) = b
  · have p : post x = pre x := by
      rw [s]
      funext i
      change x i.succ = b
      by_cases z : i.val+1=m
      · rwa [show i.succ = Fin.last m from Fin.ext z]
      exact (congrArg x (show i.succ = (⟨i.val+1, by omega⟩ : Fin m).castSucc from
        Fin.ext rfl)).trans (congrFun s _)
    rw [p,t] at u;contradiction
  have z := hue_jump (post x) b (↑m-1) (by omega) (by omega) (by
    intro i
    change x i.succ = _
    split
    · rename_i a
      exact (congrArg x (show i.succ = (⟨i.val+1, by omega⟩ : Fin m).castSucc from
        Fin.ext rfl)).trans (congrFun s _)
    rename_i a
    rw [show i.succ = Fin.last m from Fin.ext (by simp;omega)]
    exact (show ∀ b c : Bool, b ≠ c → b = !c by decide) _ _ h) G
  rw [u,tr,if_pos (by omega)] at z; contradiction

lemma arc_shift (hm : 2 ≤ m) (ho : m%2=1) {x y : Vtx (m+1)}
    (hx : ArcOK G x) (hy : ArcOK G y) (h : shiftsTo x y) : x=y := by
  have e := link h
  rcases hx with ⟨b,rfl⟩|⟨a,u⟩ <;> rcases hy with ⟨d,rfl⟩|⟨c,v⟩
  · have : b=d := congrFun e ⟨0,by omega⟩
    rw [this]
  · exact (out_constant y b hm ho e.symm c v).elim
  · exact (into_constant x d hm e a u).elim
  rw [e,c] at u;contradiction

lemma chosen_good (G : Aux) (hm : 2 ≤ m) (ho : m%2=1) : isIndependent (chosen G m) := by
  intro x hx y hy h
  apply h.1
  rcases h.2 with h|h
  · exact arc_shift hm ho ((chosen_mem _).mp hx) ((chosen_mem _).mp hy) h
  exact (arc_shift hm ho ((chosen_mem _).mp hy) ((chosen_mem _).mp hx) h).symm

end CircleDB
end

/- Represent the support of one permutation cycle by slices of a periodic stream. -/
noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

def slice (w : SeqB) (i : ℤ) (q : ℕ) : Vtx q := fun j => w (i + ↑j.val)
lemma slice_per {w : SeqB} (h : Periodic w (q:ℤ)) : Periodic (fun i => slice w i q) (q:ℤ) := by
  intro i;funext j;simp only [slice]; rw [add_right_comm,h]

lemma slice_pow {w : SeqB} (h : Periodic w (q:ℤ)) (k : ℕ) :
    (DeBruijnOddRuns.rotate q ^ k) (slice w 0 q) = slice w ↑k q := by
  funext j
  rw [rotate_pow_apply]
  unfold slice
  rw [advance_val,zero_add,Int.natCast_emod,Int.natCast_add,mod_per h,add_comm]

open Equiv.Perm in
lemma slice_orbit (hq : 0 < q) {c : Equiv.Perm (Vtx q)}
    (hc : c ∈ (DeBruijnOddRuns.rotate q).cycleFactorsFinset) :
    ∃ w : SeqB, Periodic w (q:ℤ) ∧ ∀ x : Vtx q, x ∈ c.support ↔ ∃ i, x = slice w i q := by
    obtain ⟨x,hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have r (i : ℤ) : (i%(q:ℤ)).toNat < q := by
      have := Int.emod_lt_of_pos i (show (0:ℤ) < q by omega);omega
    let w : SeqB := fun i => x ⟨(i%(↑q:ℤ)).toNat,r i⟩
    have hw : Periodic w (q:ℤ) := by
      intro i;unfold w;congr 1;apply Fin.ext;simp
    have sx : slice w 0 q = x := by
      funext j;simp only [w,slice];congr 1;apply Fin.ext
      simp [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ j.val) (by omega : (j.val:ℤ) < q)]
    have cyc := isCycleOn_support_of_mem_cycleFactorsFinset hc
    refine ⟨w,hw,fun y => ⟨fun hy => ?_,?_⟩⟩
    · obtain ⟨k,_,rfl⟩ := cyc.exists_pow_eq hx hy
      exact ⟨↑k,by rw [← slice_pow hw,sx]⟩
    rintro ⟨i,rfl⟩
    have u := Int.emod_nonneg i (show (q:ℤ) ≠ 0 by omega)
    rw [← mod_per (slice_per hw) i,← Int.toNat_of_nonneg u,← slice_pow hw,sx]
    have l := (zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
      (g := DeBruijnOddRuns.rotate q) (c := ⟨c,hc⟩) (x := x) (m := ((i%(↑q:ℤ)).toNat : ℤ))).mpr hx
    simpa only [zpow_natCast] using l

lemma slice_color (w : SeqB) (i : ℤ) (m : ℕ) (G : Aux) :
    hue G (pre (pre (slice w i (m+2)))) = windows true (↑(m+2:ℕ)) G w i := by
  unfold hue windows
  rw [show (↑(m+2:ℕ) : ℤ) = ↑m+2 by omega]
  apply color_local
  intro t a b
  rw [pad_at _ _ a (by omega)]
  unfold pre slice sh
  simp only [Fin.val_castSucc]
  congr 1;omega

lemma slice_second (w : SeqB) (i : ℤ) (m : ℕ) (G : Aux) :
    hue G (post (pre (slice w i (m+2)))) = windows true (↑(m+2:ℕ)) G w (i+1) := by
  rw [← slice_color]
  congr 1
  funext j
  simp only [pre,post,slice,Fin.val_castSucc,Fin.val_succ]
  congr 1;omega

end CircleDB
end

/- Echo gives at most one tie. In the exceptional case there are at most four,
hence at most three by oddness and the local cut balance. -/
noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

def front (G : Aux) (x : Vtx (m+2)) := hue G (pre (pre x))
def back (G : Aux) (x : Vtx (m+2)) := hue G (post (pre x))
lemma back_front (G : Aux) (x : Vtx (m+2)) :
    front G (DeBruijnOddRuns.rotate _ x) = back G x := by
  rw [front,pre_rot]
  rfl

def ties (G : Aux) (C : Finset (Vtx (m+2))) :=
  C.filter fun x => front G x = back G x
def upArcs (G : Aux) (C : Finset (Vtx (m+2))) :=
  C.filter fun x => front G x = false ∧ back G x = true

lemma tie_slice {w : SeqB} {i : ℤ}
    (e : front G (slice w i (m+2)) = back G (slice w i (m+2))) :
    Defect (windows true (↑(m+2:ℕ)) G w) (i+1) := by
  unfold front back at e
  rw [slice_color,slice_second] at e
  simpa only [Defect,add_sub_cancel_right] using e

lemma ties_bound (G : Aux) {C : Finset (Vtx (m+2))} {w : SeqB}
    (h : Periodic w (↑(m+2:ℕ))) (o : ∀ x, x ∈ C ↔ ∃ i, x = slice w i (m+2))
    (g : RuleOK true (↑(m+2:ℕ)) G w) :
    (ties G C).card ≤ 1 ∨ (ties G C).card ≤ 4 ∧ (∃ x ∈ C, ∃ b, pre x = fun _ => b) := by
  rcases g with e|⟨_,⟨⟨s,b,f⟩,a,p⟩⟩
  · left
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨l,t⟩ := Finset.mem_filter.mp hx
    obtain ⟨r,z⟩ := Finset.mem_filter.mp hy
    obtain ⟨i,rfl⟩ := (o _).mp l
    obtain ⟨j,rfl⟩ := (o _).mp r
    have u := e (tie_slice t) (tie_slice z)
    rw [show j+1-(i+1)=j-i by omega] at u
    exact funext fun v => congrFun (sh_eq_iff.mpr u) (v.val:ℤ)
  right
  refine ⟨?_,slice w s (m+2),(o _).mpr ⟨s,rfl⟩,b,?_⟩
  · let T := fun i : Fin 4 => slice w (a+i.val) (m+2)
    have l : ties G C ⊆ Finset.univ.image T := by
      intro y hy
      obtain ⟨m',t⟩ := Finset.mem_filter.mp hy
      obtain ⟨j,rfl⟩ := (o _).mp m'
      let k : ℤ := (j-a) % (↑(m+2:ℕ))
      have lo : 0 ≤ k := Int.emod_nonneg _ (by omega)
      have hi : k < (↑(m+2:ℕ) : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have b' : slice w (a+k) (m+2) = slice w j (m+2) := by
        have z := mod_per (sh_per (slice_per h) a) (j-a)
        unfold sh at z
        rwa [show a+(j-a)=j by omega] at z
      rw [← b'] at t
      have d := turn_iff.mpr (tie_slice t)
      have ub : k<4 := by
        by_contra! r
        apply d
        exact (p _ (by omega) (by omega)).trans (p _ (by omega) (by omega)).symm
      exact Finset.mem_image.mpr ⟨⟨k.toNat,by omega⟩,Finset.mem_univ _,by
        unfold T;simp only [Int.toNat_of_nonneg lo];exact b'⟩
    exact (Finset.card_le_card l).trans (Finset.card_image_le.trans (by simp))
  funext i
  exact f (i.val:ℤ) (by omega) (by have := i.isLt;omega)

end CircleDB
end

/- Double an independent set by appending a bit. Its lift need not itself be independent. -/
noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

def appendB (x : Vtx n) (b : Bool) : Vtx (n+1) := Fin.snoc x b
lemma pre_appendB (x : Vtx n) (b : Bool) : pre (appendB x b) = x := by
  funext i;simp [pre,appendB]
lemma appendB_pre (x : Vtx (n+1)) : appendB (pre x) (x (Fin.last n)) = x := by
  funext i
  cases i using Fin.lastCases <;> simp [appendB,pre]

def doubled (S : Finset (Vtx n)) :=
  S.biUnion (fun x => {appendB x false,appendB x true})

lemma doubled_card (S : Finset (Vtx n)) : (doubled S).card = 2*S.card := by
  apply card_double _ pre _ pre_appendB
  intro x h
  have e := congrFun h (Fin.last n)
  simp [appendB] at e

lemma doubled_of_pre {x : Vtx (n+1)} {S : Finset (Vtx n)} (h : pre x ∈ S) : x ∈ doubled S := by
  refine Finset.mem_biUnion.mpr ⟨pre x,h,?_⟩
  have e := appendB_pre x
  cases z : x (Fin.last n) <;> rw [z] at e <;> simp only [Finset.mem_insert,Finset.mem_singleton]
  · exact Or.inl e.symm
  exact Or.inr e.symm

end CircleDB
end

noncomputable section
namespace CircleDB
open Function OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

open Equiv.Perm
abbrev rot := DeBruijnOddRuns.rotate

/-- On one rotation cycle, rises and falls of the window color balance. -/
lemma orbit_balance {c : Equiv.Perm (Vtx (m+2))}
    (hc : c ∈ (rot (m+2)).cycleFactorsFinset) (G : Aux) :
    2*(upArcs G c.support).card + (ties G c.support).card = c.support.card := by
  let p := front (m:=m) G
  let s := back (m:=m) G
  have same : (∑ w ∈ c.support, (if s w = true then 1 else 0 : ℕ)) =
      ∑ w ∈ c.support, (if p w = true then 1 else 0 : ℕ) := by
    have cyc := isCycleOn_support_of_mem_cycleFactorsFinset hc
    let R := rot (m+2)
    refine Finset.sum_bij (fun x _ => R x) (fun x h => cyc.apply_mem_iff.mpr h)
      (fun x _ y _ e => R.injective e) ?_ ?_
    · intro y h
      refine ⟨R.symm y,cyc.apply_mem_iff.mp ?_,R.apply_symm_apply _⟩
      exact (R.apply_symm_apply y).symm ▸ h
    intro x _
    simp only [p,s,R,rot,back_front]
  have localBalance (w : Vtx (m+2)) :
    2 * (if p w = false ∧ s w = true then 1 else 0 : ℕ) + (if p w = s w then 1 else 0) +
      (if p w = true then 1 else 0) = 1 + (if s w = true then 1 else 0) := by
    cases p w <;> cases s w <;> decide
  have total := Finset.sum_congr (s₁ := c.support) rfl (fun w _ => localBalance w)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, same,Finset.sum_const,
    nsmul_eq_mul,mul_one] at total
  simpa only [p,s,upArcs,ties,Finset.sum_boole,Nat.cast_id] using Nat.add_right_cancel total

lemma orbit_lower {c : Equiv.Perm (Vtx (m+2))} (hc : c ∈ (rot (m+2)).cycleFactorsFinset)
    (h : 3 ≤ m) (ho : Odd (m+2)) (g : Smaller (↑(m+2:ℕ)) G) :
    c.support.card / 2 ≤ (doubled (chosen G m) ∩ c.support).card := by
  have cycOdd : Odd c.support.card := ho.of_dvd_nat (DeBruijnCycleUpper.factor_length_dvd hc)
  have eq := orbit_balance hc G
  have sub : upArcs G c.support ⊆ doubled (chosen G m) ∩ c.support := by
    intro x hx
    obtain ⟨a,e⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr ⟨doubled_of_pre ((chosen_mem _).mpr (Or.inr e)),a⟩
  have bound := Finset.card_le_card sub
  obtain ⟨r,er⟩ := cycOdd
  obtain ⟨w,hw,orb⟩ := slice_orbit (by omega) hc
  obtain ⟨t,et⟩ := ho
  have ok := rule hw (by omega) (by omega) g true
  rcases ties_bound G hw orb ok with l|⟨l,x,hx,b,hb⟩
  · omega
  have n : x ∉ upArcs G c.support := by
    intro a
    obtain ⟨_,p,u⟩ := Finset.mem_filter.mp a
    unfold front at p
    unfold back at u
    rw [hb] at p u
    exact Bool.false_ne_true (p.symm.trans u)
  have add : insert x (upArcs G c.support) ⊆ doubled (chosen G m) ∩ c.support :=
    Finset.insert_subset (Finset.mem_inter.mpr
      ⟨doubled_of_pre ((chosen_mem _).mpr (Or.inl ⟨b,hb⟩)),hx⟩) sub
  have strict := Finset.card_le_card add
  rw [Finset.card_insert_of_notMem n] at strict
  omega

end CircleDB
end

noncomputable section
namespace CircleDB
open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2 DeBruijnOddRuns DeBruijnOddChain
variable {m n q : ℕ} {G : Aux}

open Equiv.Perm DeBruijnCycleUpper

/-- The doubled set contains both fixed points and half (rounded down) of
each nontrivial orbit. The strict part of the odd upper bound saves one. -/
lemma compare_by_orbits {n : ℕ} (hn : Odd n) (hn3 : 2 < n) (S : Finset (Vtx n))
    (fixed : ∀ b, (fun _ => b) ∈ S)
    (component : ∀ c ∈ (rot n).cycleFactorsFinset,
      c.support.card / 2 ≤ (S ∩ c.support).card) :
    indepNum n + 1 ≤ S.card := by
  classical
  let R := rot n
  let C := R.cycleFactorsFinset
  let z : Vtx n := fun _ => false
  let o : Vtx n := fun _ => true
  have zo : z ≠ o := fun h => Bool.false_ne_true (congrFun h (⟨0, by omega⟩ : Fin n))
  let constants : Finset (Vtx n) := {z, o}
  have ccard : constants.card = 2 := by simp [constants, zo]
  have csupp : R.support = Finset.univ \ constants := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, constants, Finset.mem_insert,
      Finset.mem_singleton, mem_support, R, z, o]
    exact not_congr (fixed_iff_constants (by omega) w)
  have suppSize : R.support.card + 2 = 2 ^ n := by
    rw [csupp, Finset.card_sdiff_of_subset (Finset.subset_univ _), ccard, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have : 2 ≤ 2 ^ n := by
      exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have factorsSeparate : (↑C : Set (Equiv.Perm (Vtx n))).PairwiseDisjoint support := by
    intro a ha b hb ne
    exact (cycleFactorsFinset_pairwise_disjoint R ha hb ne).disjoint_support
  have partition : R.support = C.biUnion support := by
    ext w
    rw [mem_support_iff_mem_support_of_mem_cycleFactorsFinset, Finset.mem_biUnion]
  have partSelected : S ∩ R.support = C.biUnion (fun c => S ∩ c.support) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hs, hr⟩ := Finset.mem_inter.mp hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp (partition ▸ hr)
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_inter.mpr ⟨hs, hw'⟩⟩
    · intro hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hs, hC⟩ := Finset.mem_inter.mp hw'
      exact Finset.mem_inter.mpr ⟨hs, partition.symm ▸ Finset.mem_biUnion.mpr ⟨c, hc, hC⟩⟩
  have cOdd (c : Equiv.Perm (Vtx n)) (hc : c ∈ C) : Odd c.support.card :=
    hn.of_dvd_nat (factor_length_dvd hc)
  let upper := ∑ c ∈ C, c.support.card / 2
  have sumCard : 2 * upper + C.card = R.support.card := by
    rw [partition, Finset.card_biUnion factorsSeparate]
    change 2 * (∑ c ∈ C, c.support.card / 2) + C.card = _
    have ones : (∑ _c ∈ C, (1 : ℕ)) = C.card := by simp
    rw [Finset.mul_sum, ← ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨m, hm⟩ := cOdd c hc
    omega
  have selectedSeparate : (↑C : Set (Equiv.Perm (Vtx n))).PairwiseDisjoint
      (fun c => S ∩ c.support) := by
    intro a ha b hb ne
    exact (factorsSeparate ha hb ne).mono Finset.inter_subset_right Finset.inter_subset_right
  have selSum : (S ∩ R.support).card = ∑ c ∈ C, (S ∩ c.support).card := by
    rw [partSelected, Finset.card_biUnion selectedSeparate]
  have nonconstantBound : upper ≤ (S ∩ R.support).card := by
    rw [selSum]
    exact Finset.sum_le_sum component
  have constantSubset : constants ⊆ S \ R.support := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨?_,by simp [csupp,hx]⟩
    simp only [constants,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> exact fixed _
  have constantBound := Finset.card_le_card constantSubset
  rw [ccard] at constantBound
  have cardinal := Finset.card_inter_add_card_sdiff S R.support
  have odd_bound : 2 * indepNum n + (C.card + 2) ≤ 2 ^ n + 2 := odd_cycle_upper hn hn3
  omega

lemma comparison (m : ℕ) (hm : 3 ≤ m) (ho : Odd (m+2)) :
    indepNum (m+2) + 1 ≤ 2 * indepNum (m+1) := by
  obtain ⟨G,g⟩ := smaller_exists (↑(m+2:ℕ))
  have u : indepNum (m+2) + 1 ≤ (doubled (chosen G m)).card := by
    apply compare_by_orbits ho (by omega)
    · intro b
      exact doubled_of_pre ((chosen_mem _).mpr (Or.inl ⟨b,rfl⟩))
    intro c hc
    exact orbit_lower hc hm ho g
  rw [doubled_card] at u
  obtain ⟨r,e⟩ := ho
  exact u.trans (Nat.mul_le_mul_left 2 (le_independence (chosen_good G (by omega) (by omega))))

end CircleDB
end


theorem OMA.solution : type_of% @OMA.S_oeis_a006946.main := by
  have h1 : OMA.R_oeis_a006946_R2.H1 := OddBruijn.odd_independence
  apply OMA.R_oeis_a006946_R2.main h1
  apply DeBruijnXorScout.h2_iff_sharp_count.mpr
  intro n hn he
  by_cases h2 : n = 2
  · subst h2
    have a3 := h1 3 (by norm_num) (by decide)
    have nk : OMA.S_oeis_a006946.binaryNecklaces 3 = 4 := by decide
    have := DeBruijnSmallLower.indepNum2_lower
    show OMA.S_oeis_a006946.indepNum 3 + 1 ≤ 2 * OMA.S_oeis_a006946.indepNum 2
    rw [nk] at a3
    omega
  · obtain ⟨r, hr⟩ := he
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact CircleDB.comparison m (by omega) ⟨r, by omega⟩
