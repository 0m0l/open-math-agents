import OMAReductions.R_oeis_a289194_R3

-- Reduction oeis-a289194.R3.H1.R2 of step oeis-a289194.R3.H1
-- Credit: @Cameron-Lyons
/-!
# A counting reduction for recurrence in A289194

At an upward crossing of X, all compatible neighbors up to X must
already have appeared. If no odd part recurs, all sufficiently late
terms avoid the neighbors of any fixed finite set. Apply that
observation twice more to exclude exceptional early visits.

A neighbor y with a compatible z ≤ T that is itself adjacent to a
bounded seed must then have a successor at most T. These successors
are distinct. Thus at most T such y are possible, and we may allow
another T exceptional y. The crossing argument develops A289194.R3.H1.R1
and note 2386051. Here neither arithmetic hypothesis refers to the walk.
-/

namespace OMA.R_oeis_a289194_R3_H1_R2

open OMA.S_oeis_a289194

/-- At arbitrarily large cutoffs X, every positive x ≤ X has more than
2T compatible neighbors up to X, where T is at least a fixed power
of X strictly above the square root. -/
def H1 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ L : ℕ, ∃ X T : ℕ, L ≤ X ∧ X^(k+1) ≤ T^(2*k) ∧
    ∀ x : ℕ, 0 < x → x ≤ X → ∃ V : Finset ℕ, 2*T < V.card ∧
      ∀ y ∈ V, 0 < y ∧ y ≤ X ∧ NoIsolatedOne (x*y)

/-- Above any such power threshold T, all but at most T of the
positive integers up to X have a common neighbor ≤ T with some
bounded positive seed. The seed bound may depend on the exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ K L : ℕ, ∀ X T : ℕ, L ≤ X → X^(k+1) ≤ T^(2*k) →
    ∃ E : Finset ℕ, E.card ≤ T ∧ ∀ y : ℕ, 0 < y → y ≤ X → y ∉ E →
      ∃ z h : ℕ, 0 < z ∧ z ≤ T ∧ 0 < h ∧ h ≤ K ∧
        NoIsolatedOne (y*z) ∧ NoIsolatedOne (z*h)

section

-- The shift arguments are from R3 and R1.H2.R1.

private theorem noIsolatedOne_shift (x offset : ℕ) (h : NoIsolatedOne x) :
    NoIsolatedOne (2 ^ offset * x) := by
  have bit (i : ℕ) : (2 ^ offset * x).testBit i = true ↔
      offset ≤ i ∧ x.testBit (i - offset) = true := by
    simp [Nat.testBit_two_pow_mul]
  intro i hi
  obtain ⟨hoffset, hbit⟩ := (bit i).mp hi
  rcases h _ hbit with hright | ⟨hpos, hleft⟩
  · left
    refine (bit _).mpr ⟨by omega, ?_⟩
    rwa [show i + 1 - offset = i - offset + 1 by omega]
  · right
    refine ⟨by omega, (bit _).mpr ⟨by omega, ?_⟩⟩
    rwa [show i - 1 - offset = (i - offset) - 1 by omega]

private theorem bit_succ_mul_two (x i : ℕ) : (x * 2).testBit (i + 1) = x.testBit i := by
  simpa using Nat.testBit_mul_two_pow x (i + 1) 1

private theorem noIsolatedOne_mul_two (x : ℕ) :
  NoIsolatedOne (x * 2) → NoIsolatedOne x := by
  intro h i hi
  have hbit : (x * 2).testBit (i + 1) = true := (bit_succ_mul_two x i).trans hi
  rcases h _ hbit with hn | ⟨_, hp⟩
  · exact Or.inl (by simpa only [bit_succ_mul_two] using hn)
  · rw [Nat.add_sub_cancel] at hp
    cases i with
    | zero => simp at hp
    | succ j =>
      exact Or.inr ⟨by omega, by simpa only [bit_succ_mul_two, Nat.add_sub_cancel] using hp⟩

private theorem inj {a : ℕ → ℕ} (ha : IsSeq a) : Function.Injective a := by
  have distinct {i j : ℕ} (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j => exact (ha.2 j).1.2.1 i (by omega)
  intro i j e
  rcases lt_trichotomy i j with l | rfl | l
  · exact (distinct l e).elim
  · rfl
  · exact (distinct l e.symm).elim

private theorem pos {a : ℕ → ℕ} (ha : IsSeq a) (i : ℕ) : 0 < a i := by
  cases i with
  | zero => rw [ha.1]; decide
  | succ j => exact (ha.2 j).1.1

private theorem escapes {a : ℕ → ℕ} (ha : IsSeq a) (M : ℕ) :
    ∃ i : ℕ, ∀ n ≥ i, M < a n := by
  have ht := (inj ha).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  exact Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_gt_atTop M))

-- Missing one multiple of each odd part eventually excludes
-- compatibility with every fixed positive integer.
private theorem avoidOne {a : ℕ → ℕ} (ha : IsSeq a)
    (missing : ∀ u : ℕ, Odd u → ∃ k : ℕ, ∀ n, a n ≠ 2^k*u) (u : ℕ) (hu : 0 < u) :
    ∃ D : ℕ, ∀ i ≥ D, ¬ NoIsolatedOne (a i*u) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rcases Nat.even_or_odd u with ⟨w,hw⟩ | odd
    · obtain ⟨D,hD⟩ := ih w (by omega) (by omega)
      refine ⟨D,fun i hi g => hD i hi (noIsolatedOne_mul_two _ ?_)⟩
      rwa [mul_assoc,show w*2=u by omega]
    · obtain ⟨k,hk⟩ := missing u odd
      obtain ⟨D,hD⟩ := escapes ha (2^k*u)
      refine ⟨D,?_⟩
      intro i hi g
      apply not_le.mpr (hD (i+1) (by omega))
      apply (ha.2 i).2
      refine ⟨by positivity,fun j _ => hk j,?_⟩
      rw [mul_left_comm]
      exact noIsolatedOne_shift _ _ g

private theorem avoidFinite {a : ℕ → ℕ} (ha : IsSeq a)
    (missing : ∀ u : ℕ, Odd u → ∃ k : ℕ, ∀ n, a n ≠ 2^k*u) (M : ℕ) :
    ∃ D : ℕ, ∀ i ≥ D, ∀ h : ℕ, 0 < h → h ≤ M → ¬ NoIsolatedOne (a i*h) := by
  induction M with
  | zero => exact ⟨0,by intros; omega⟩
  | succ M ih =>
    obtain ⟨D,hD⟩ := ih
    obtain ⟨E,hE⟩ := avoidOne ha missing (M+1) (by omega)
    refine ⟨max D E,?_⟩
    intro i hi h posh leh
    rcases Nat.eq_or_lt_of_le leh with rfl|l
    · exact hE i (by omega)
    · exact hD i (by omega) h posh (by omega)

-- All visits to a neighbor of a seed take place in an initial segment.
-- Later, a term adjacent to such a neighbor must find it unused.
private theorem deadline {a : ℕ → ℕ} (ha : IsSeq a)
    (missing : ∀ u : ℕ, Odd u → ∃ k : ℕ, ∀ n, a n ≠ 2^k*u) (K : ℕ) :
    ∃ C : ℕ, ∀ i ≥ C, ∀ z h : ℕ, 0 < z → 0 < h → h ≤ K →
      NoIsolatedOne (a i*z) → NoIsolatedOne (z*h) → a (i+1) ≤ z := by
  obtain ⟨B,hB⟩ := avoidFinite ha missing K
  obtain ⟨C,hC⟩ := avoidFinite ha missing ((Finset.range B).sup a)
  refine ⟨C,?_⟩
  intro i hi z h zp hp hk yz zh
  apply (ha.2 i).2
  refine ⟨zp,?_,yz⟩
  intro j _ ej
  by_cases b : B ≤ j
  · apply hB j b h hp hk
    rwa [ej]
  · have small : a j ≤ (Finset.range B).sup a :=
      Finset.le_sup (Finset.mem_range.mpr (by omega))
    exact hC i hi z zp (ej ▸ small) yz

private theorem crossing {a : ℕ → ℕ} (ha : IsSeq a) (D X : ℕ) (start : a D ≤ X) :
    ∃ n ≥ D, a n ≤ X ∧ X < a (n+1) := by
  by_contra! none
  have bounded (j : ℕ) : a (D+j) ≤ X := by
    induction j with
    | zero => exact start
    | succ j ih => exact none (D+j) (by omega) ih
  obtain ⟨t,late⟩ := escapes ha X
  exact (late (D+t) (by omega)).not_ge (bounded t)

-- Every compatible y below the crossing has already appeared. If the
-- crossing term avoids a fixed finite prefix then all these visits are late.
private theorem forced {a : ℕ → ℕ} (ha : IsSeq a) {n X C : ℕ}
    (jump : X < a (n+1)) (avoids : ∀ h : ℕ, 0 < h → h ≤ (Finset.range C).sup a →
      ¬ NoIsolatedOne (a n*h)) (y : ℕ) (yp : 0 < y) (ys : y ≤ X)
    (edge : NoIsolatedOne (a n*y)) :
    a (Function.invFun a y) = y ∧ C ≤ Function.invFun a y := by
  have occurs : ∃ j, a j = y := by
    by_contra! fresh
    exact jump.not_ge (((ha.2 n).2 ⟨yp,fun j _ => fresh j,edge⟩).trans ys)
  have eq := Function.invFun_eq occurs
  refine ⟨eq,?_⟩
  by_contra! early
  apply avoids y yp _ edge
  rw [← eq]
  exact Finset.le_sup (Finset.mem_range.mpr early)

end

theorem main : H1 → H2 → OMA.R_oeis_a289194_R3.H1 := by
  rintro ⟨k,hk,dense⟩ sparse a ha
  classical
  by_contra! missing
  obtain ⟨K,L,cover⟩ := sparse k hk
  obtain ⟨C,bound⟩ := deadline ha missing K
  obtain ⟨D,stop⟩ := avoidFinite ha missing ((Finset.range C).sup a)
  obtain ⟨X,T,large,power,many⟩ := dense (max L (a D))
  obtain ⟨n,late,small,jump⟩ := crossing ha D X (by omega)
  obtain ⟨V,hV,near⟩ := many (a n) (pos ha n) small
  obtain ⟨E,hE,few⟩ := cover X T (by omega) power
  have visited (y : ℕ) (hy : y ∈ V) :
      a (Function.invFun a y) = y ∧ C ≤ Function.invFun a y := by
    obtain ⟨yp,ys,ok⟩ := near y hy
    exact forced ha jump (stop n late) y yp ys ok
  -- Map each nonexceptional neighbor to its actual successor.
  have room : (V \ E).card ≤ (Finset.Icc 1 T).card := by
    refine Finset.card_le_card_of_injOn (fun y => a (Function.invFun a y + 1)) ?_ ?_
    · intro y hy
      obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨eq,after⟩ := visited y mem
      obtain ⟨yp,ys,_⟩ := near y mem
      obtain ⟨z,h,zp,zt,hp,hs,yz,zh⟩ := few y yp ys out
      have le := bound _ after z h zp hp hs (by rwa [eq]) zh
      exact Finset.mem_Icc.mpr ⟨pos ha _,le.trans zt⟩
    · intro y hy z hz equal
      have e : Function.invFun a y = Function.invFun a z := Nat.succ.inj (inj ha equal)
      exact (visited _ (Finset.mem_sdiff.mp hy).1).1.symm.trans
        ((congrArg a e).trans (visited _ (Finset.mem_sdiff.mp hz).1).1)
  rw [Nat.card_Icc] at room
  have := Finset.le_card_sdiff E V
  omega

end OMA.R_oeis_a289194_R3_H1_R2
