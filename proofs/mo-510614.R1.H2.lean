import OMAReductions.R_mo_510614_R1

/-!
# Uniform domination for the initial value of a longest increasing subsequence

Given a permutation of n letters, sort two ranks below the smallest
possible starting value. The resulting two-letter prefix must increase
the optimal length twice. We count these extensions using reversible
rank insertion on pairs of lattice words, and use Cauchy–Schwarz for
the square sums of their shape dimensions. Markov's inequality yields
the common integrable bound 7/(1+t²).

The combinatorial construction, its inverse, the first-row length
theorem and the dimension sums are proved below.
-/

/-!
# Two additional first-row boxes and a uniform second moment

Count permutations whose longest increasing subsequence loses two positions
when the first two letters are removed. The extension count lower-bounds the
sum of the squares of the possible starting values. Its square
is bounded by the product of the two permutation cardinalities.
-/

namespace OMA.LISFiniteBound
open OMA.S_mo_510614 MeasureTheory Real Set
open scoped BigOperators

/-- Sort a pair of ranks below the smallest possible starting value. The
resulting two-letter extension together with the order bit records that pair. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
      IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
    let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
    (∑ perm : Equiv.Perm (Fin n), (firstMin perm)^2) ≤ 2*N

/-- Two consecutive first-row additions in Plancherel growth. By RSK the
event count is the inner product of the two standard-tableau dimension
vectors indexed by λ and by λ with two additional first-row cells. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
      IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
    let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
    N^2 ≤ n.factorial*(n+2).factorial

theorem main : H1 → H2 → OMA.R_mo_510614_R1.H2 := by
  classical
  intro h₁ h₂
  refine ⟨fun t : ℝ => 7/(1+t^2),?_,?_⟩
  · simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (7:ℝ)
  intro n t
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,Real.sqrt_zero,div_zero,Ioo_self,indicator_empty,
      Finset.sum_const_zero,zero_div]
    positivity
  let afterTwo := fun perm : Equiv.Perm (Fin (n+2)) => sSup {k : ℕ | ∃ S : Finset (Fin (n+2)),
    IsInc perm S ∧ (∀ i∈S, 2 ≤ i.val) ∧ S.card=k}
  let N := (Finset.univ.filter (fun perm : Equiv.Perm (Fin (n+2)) => afterTwo perm+2=lis perm)).card
  have hsum : (∑ perm : Equiv.Perm (Fin n), ((firstMin perm : ℝ)^2)) ≤ 2*(N:ℝ) := by
    exact_mod_cast h₁ n
  have fac : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have sz : (1:ℝ)≤n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn' : (0:ℝ)<n := lt_of_lt_of_le zero_lt_one sz
  have hcard : (N:ℝ)^2 ≤ (n.factorial:ℝ)*((n:ℝ)+2)*(n+1)*(n.factorial:ℝ) := by
    have h : N^2 ≤ n.factorial*(n+2).factorial := h₂ n
    rw [Nat.factorial_succ,Nat.factorial_succ] at h
    exact_mod_cast (show N^2≤n.factorial*(n+2)*(n+1)*n.factorial by simpa only [Nat.mul_assoc] using h)
  have inc : ((n:ℝ)+2)*(n+1)≤(3*n)^2 := by
    have t1 : (n:ℝ)+2≤3*n := by linarith
    have t2 : (n:ℝ)+1≤3*n := by linarith
    simpa only [pow_two] using mul_le_mul t1 t2 (by positivity) (by positivity)
  have nc : (N:ℝ)≤3*(n:ℝ)*n.factorial := by
    by_contra! bad
    have p := mul_self_lt_mul_self (show 0≤3*(n:ℝ)*n.factorial by positivity) bad
    have e := mul_le_mul_of_nonneg_right inc (sq_nonneg (n.factorial:ℝ))
    nlinarith only [p,hcard,e]
  let X := fun perm : Equiv.Perm (Fin n) => (firstMin perm : ℝ)/sqrt n
  let W := fun perm : Equiv.Perm (Fin n) => (Ioo 0 (X perm)).indicator (fun _ => (1:ℝ)) t
  have w_one (perm : Equiv.Perm (Fin n)) : W perm ≤ 1 := by
    by_cases h : t∈Ioo 0 (X perm) <;> simp [W,h]
  have w_two (perm : Equiv.Perm (Fin n)) : t^2*W perm ≤ (X perm)^2 := by
    by_cases h : t∈Ioo 0 (X perm)
    · simp only [W,indicator_of_mem h,mul_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2.le) (show 0≤X perm+t by linarith [h.1,h.2])]
    · simp only [W,indicator_of_notMem h,mul_zero];exact sq_nonneg _
  have total₁ : (∑ perm, W perm) ≤ (n.factorial:ℝ) := by
    simpa [Fintype.card_perm] using (Finset.sum_le_sum (fun perm (_ : perm∈Finset.univ) => w_one perm))
  have total₂ : t^2*(∑ perm, W perm) ≤ 6*(n.factorial:ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun perm _ => w_two perm)).trans ?_
    simp only [X,div_pow,Real.sq_sqrt hn'.le,←Finset.sum_div]
    apply (div_le_iff₀ hn').mpr
    linarith only [hsum,nc]
  change (∑ perm, W perm)/(n.factorial:ℝ) ≤ 7/(1+t^2)
  apply (div_le_div_iff₀ fac (by positivity)).mpr
  linarith only [total₁,total₂]

end OMA.LISFiniteBound

/-! An injection recording the order of a pair of ranks and the two letters
they prepend to a permutation. Both new letters can precede an old LIS. -/

namespace OMA.LISPrefixes
open OMA.S_mo_510614
open scoped BigOperators

private noncomputable def prep {n : ℕ} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  let f : Fin (n+1) → Fin (n+1) := Fin.cons p (fun i => p.succAbove (σ i))
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp [f,Fin.ne_succAbove]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [f,Fin.succAbove_ne]
      | succ j =>
        intro h
        have h' : p.succAbove (σ i) = p.succAbove (σ j) := h
        rw [σ.injective ((Fin.strictMono_succAbove p).injective h')]))

@[simp] private lemma prep_zero {n} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    prep p σ 0 = p := rfl

@[simp] private lemma prep_succ {n} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    prep p σ i.succ = p.succAbove (σ i) := rfl

private lemma prep_recovers {n} {p q : Fin (n+1)} {σ τ : Equiv.Perm (Fin n)}
    (h : prep p σ = prep q τ) : p=q ∧ σ=τ := by
  have h0 := DFunLike.congr_fun h 0
  simp only [prep_zero] at h0
  subst q
  refine ⟨rfl,Equiv.ext fun i => (Fin.strictMono_succAbove p).injective ?_⟩
  exact DFunLike.congr_fun h i.succ

private lemma inc_sizes_bounded {n} (σ : Equiv.Perm (Fin n)) :
    BddAbove {k : ℕ | ∃ S, IsInc σ S ∧ S.card=k} := by
  refine ⟨n,?_⟩
  rintro _ ⟨S,_,rfl⟩
  simpa using S.card_le_univ

private lemma length_le {n} {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (h : IsInc σ S) : S.card ≤ lis σ :=
  le_csSup (inc_sizes_bounded σ) ⟨S,h,rfl⟩

private lemma has_lis {n} (σ : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin n), IsInc σ S ∧ S.card=lis σ := by
  apply Nat.sSup_mem _ (inc_sizes_bounded σ)
  exact ⟨0,∅,by simp [IsInc],rfl⟩

private lemma has_start {n : ℕ} (σ : Equiv.Perm (Fin n)) (hM : 0 < firstMin σ) :
    ∃ S : Finset (Fin n), ∃ h : S.Nonempty, IsInc σ S ∧ S.card=lis σ ∧
      firstMin σ = (σ (S.min' h) : ℕ)+1 := by
  let V : Set ℕ := {v | ∃ S : Finset (Fin n), ∃ h : S.Nonempty,
    IsInc σ S ∧ S.card=lis σ ∧ v=(σ (S.min' h):ℕ)+1}
  change sInf V ∈ V
  apply Nat.sInf_mem
  by_contra h
  change 0 < sInf V at hM
  rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty] at hM
  omega

private def shift {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n+1)) :=
  S.map (Fin.succEmb n)

private def strip {n : ℕ} (T : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.succ ∈ T

@[simp] private lemma mem_shift {n} (S : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ shift S ↔ i ∈ S := by simp [shift,Finset.mem_map]

@[simp] private lemma zero_not_shift {n} (S : Finset (Fin n)) :
    (0 : Fin (n+1)) ∉ shift S := by simp [shift,Finset.mem_map]

@[simp] private lemma card_shift {n} (S : Finset (Fin n)) :
    (shift S).card=S.card := Finset.card_map _

@[simp] private lemma mem_strip {n} (T : Finset (Fin (n+1))) (i : Fin n) :
    i ∈ strip T ↔ i.succ ∈ T := by simp [strip]

private lemma rebuild {n} (T : Finset (Fin (n+1))) (h0 : (0 : Fin (n+1)) ∉ T) :
    shift (strip T) = T := by
  ext x
  induction x using Fin.cases with
  | zero => simp [h0]
  | succ i => simp

private lemma card_strip_bound {n} (T : Finset (Fin (n+1))) : T.card ≤ (strip T).card+1 := by
  have h : T ⊆ insert 0 (shift (strip T)) := by
    intro x
    induction x using Fin.cases with
    | zero => simp
    | succ i => simp
  exact (Finset.card_le_card h).trans_eq (by simp)

private lemma inc_shift {n} {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (p : Fin (n+1)) (h : IsInc σ S) : IsInc (prep p σ) (shift S) := by
  intro i hi j hj hij
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
  exact Fin.strictMono_succAbove _ (h a ha b hb (Fin.succ_lt_succ_iff.mp hij))

private lemma inc_strip {n} {σ : Equiv.Perm (Fin n)} {T : Finset (Fin (n+1))}
    {p : Fin (n+1)} (h : IsInc (prep p σ) T) : IsInc σ (strip T) := by
  intro i hi j hj hij
  exact (Fin.strictMono_succAbove p).lt_iff_lt.mp
    (h i.succ ((mem_strip _ _).mp hi) j.succ ((mem_strip _ _).mp hj) (Fin.succ_lt_succ_iff.mpr hij))

private lemma prep_length_le {n} (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    lis (prep p σ) ≤ lis σ + 1 := by
  obtain ⟨T,hT,hc⟩ := has_lis (prep p σ)
  rw [← hc]
  exact (card_strip_bound T).trans (Nat.add_le_add_right (length_le (inc_strip hT)) 1)

private noncomputable def afterTwo {n} (π : Equiv.Perm (Fin (n+2))) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin (n+2)), IsInc π T ∧ (∀ i ∈ T, 2 ≤ i.val) ∧ T.card=k}

private lemma afterTwo_prep {n} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) (q : Fin (n+2)) :
    afterTwo (prep q (prep p σ)) = lis σ := by
  let τ := prep q (prep p σ)
  let V : Set ℕ := {k | ∃ T : Finset (Fin (n+2)), IsInc τ T ∧ (∀ i : Fin (n+2), i ∈ T → (2 : ℕ) ≤ i.val) ∧ T.card=k}
  change sSup V = lis σ
  have hd : BddAbove V := by
    refine ⟨n+2,?_⟩
    rintro _ ⟨T,_,_,rfl⟩
    simpa using T.card_le_univ
  have hx : V.Nonempty := ⟨0,∅,by simp [IsInc],by simp,rfl⟩
  apply le_antisymm
  · apply csSup_le hx
    rintro _ ⟨T,hT,hpos,rfl⟩
    have h0 : (0 : Fin (n+2)) ∉ T := by
      intro hm
      exact (by decide : ¬2 ≤ 0) (hpos 0 hm)
    have h1 : (0 : Fin (n+1)) ∉ strip T := by
      intro hm
      exact (by decide : ¬2 ≤ 1) (hpos _ ((mem_strip _ _).mp hm))
    have he : shift (shift (strip (strip T)))=T := by rw [rebuild _ h1,rebuild _ h0]
    have hc := congrArg Finset.card he
    simp only [card_shift] at hc
    rw [←hc]
    exact length_le (inc_strip (inc_strip hT))
  · apply le_csSup hd
    obtain ⟨S,hS,hc⟩ := has_lis σ
    refine ⟨shift (shift S),inc_shift q (inc_shift p hS),?_,by simp [hc]⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hj
    change 2 ≤ a.val+1+1
    omega

private lemma add_prefix {n} (p : Fin (n+1)) {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hS : IsInc σ S) (hp : ∀ i∈S, p.val ≤ (σ i).val) :
    IsInc (prep p σ) (insert 0 (shift S)) := by
  intro i hi j hj hij
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (lt_irrefl _ hij).elim
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
      change p < p.succAbove (σ b)
      have he := Fin.succAbove_of_le_castSucc p (σ b) (hp b hb)
      rw [he]
      change p.val < (σ b).val+1
      exact Nat.lt_succ_of_le (hp b hb)
  · rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (not_lt_of_ge (Fin.zero_le i) hij).elim
    · exact inc_shift p hS i hi j hj hij

private lemma prep_event {n} (σ : Equiv.Perm (Fin n)) (p : Fin (n+1)) (q : Fin (n+2))
    (hqp : q.val ≤ p.val) (hp : p.val < firstMin σ) :
    afterTwo (prep q (prep p σ))+2 = lis (prep q (prep p σ)) := by
  rw [afterTwo_prep]
  apply le_antisymm
  · obtain ⟨S,hs,hinc,hc,hstart⟩ := has_start σ (by omega)
    have hval (i) (hi : i∈S) : p.val ≤ (σ i).val := by
      have hm := S.min'_le i hi
      rcases hm.eq_or_lt with he|he
      · rw [←he]
        omega
      · have h := hinc _ (S.min'_mem hs) i hi he
        change (σ (S.min' hs)).val < (σ i).val at h
        omega
    have hval' (j) (hj : j ∈ insert 0 (shift S)) : q.val ≤ ((prep p σ) j).val := by
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hqp
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
        change q.val ≤ (p.succAbove (σ b)).val
        rw [Fin.succAbove_of_le_castSucc p (σ b) (hval b hb)]
        exact hqp.trans ((hval b hb).trans (Nat.le_succ _))
    have hlen := length_le (add_prefix q (add_prefix p hinc hval) hval')
    simp [hc] at hlen
    omega
  · have h1 := prep_length_le p σ
    have h2 := prep_length_le q (prep p σ)
    omega

private lemma rank_lt {n} {σ : Equiv.Perm (Fin n)} (u : Fin (firstMin σ)) : u.val < n := by
  obtain ⟨S,h,_,_,hs⟩ := has_start σ (Nat.zero_lt_of_lt u.isLt)
  have hi := (σ (S.min' h)).isLt
  have hu := u.isLt
  omega

private def outer {n} {σ : Equiv.Perm (Fin n)} (u v : Fin (firstMin σ)) : Fin (n+2) :=
  ⟨min u.val v.val,by have h:=rank_lt u;omega⟩

private def inner {n} {σ : Equiv.Perm (Fin n)} (u v : Fin (firstMin σ)) : Fin (n+1) :=
  ⟨max u.val v.val,by have h:=rank_lt u;have h':=rank_lt v;omega⟩

private abbrev Domain (n : ℕ) :=
  Σ σ : Equiv.Perm (Fin n), Fin (firstMin σ) × Fin (firstMin σ)

private abbrev Event (n : ℕ) :=
  {τ : Equiv.Perm (Fin (n+2)) // afterTwo τ+2=lis τ}

private noncomputable def encode {n} (x : Domain n) : Event n × Bool :=
  let σ := x.1
  let u := x.2.1
  let v := x.2.2
  (⟨prep (outer u v) (prep (inner u v) σ),
    prep_event _ _ _ ((min_le_left _ _).trans (le_max_left _ _)) (max_lt u.isLt v.isLt)⟩,
    decide (u.val ≤ v.val))

private lemma encode_inj {n} : Function.Injective (@encode n) := by
  rintro ⟨σ,u,v⟩ ⟨τ,a,b⟩ h
  have hπ := congrArg (fun z : Event n × Bool => z.1.val) h
  obtain ⟨ho,hi⟩ := prep_recovers hπ
  obtain ⟨hi,hστ⟩ := prep_recovers hi
  change σ=τ at hστ
  subst τ
  have hmin : min u.val v.val = min a.val b.val := congrArg Fin.val ho
  have hmax : max u.val v.val = max a.val b.val := congrArg Fin.val hi
  have hbit : decide (u.val≤v.val) = decide (a.val≤b.val) := congrArg Prod.snd h
  have eqs : u.val=a.val ∧ v.val=b.val := by
    by_cases h₁ : u.val≤v.val <;> by_cases h₂ : a.val≤b.val <;>
      simp [h₁,h₂] at hbit <;> omega
  have hu : u=a := Fin.ext eqs.1
  have hv : v=b := Fin.ext eqs.2
  cases hu
  cases hv
  rfl

theorem pairs_bound : OMA.LISFiniteBound.H1 := by
  classical
  intro n
  have h := Fintype.card_le_of_injective (@encode n) encode_inj
  have he : Fintype.card (Event n) = (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n+2)) => afterTwo τ+2=lis τ)).card :=
    Fintype.card_of_subtype _ (by intro τ; simp)
  rw [Fintype.card_prod,he] at h
  let G := Finset.univ.filter (fun τ : Equiv.Perm (Fin (n+2)) => afterTwo τ+2=lis τ)
  have hh : (∑ σ : Equiv.Perm (Fin n), (firstMin σ)^2) ≤ 2*G.card := by
    simpa [Domain,G,Fintype.card_sigma,Fintype.card_prod,pow_two,Nat.mul_comm] using h
  apply hh.trans_eq
  congr 2

end OMA.LISPrefixes

/-!
# Rank insertion on pairs of lattice words

Lists are written in reverse growth order. Inserting a new ranked letter
puts a zero just above its smaller predecessors. A carried row number
increases exactly when it meets its own number in a larger position.
The two outgoing words record the rows by value and by time respectively.
-/

namespace RankWord

/-- A lattice word. On appending a row label, the preceding row must
have more cells, except for the first row. -/
def Ballot : List ℕ → Prop
  | [] => True
  | x::w => Ballot w ∧ (x=0 ∨ w.count x < w.count (x-1))

def Corner (w : List ℕ) (c : ℕ) := w.count (c+1) < w.count c

def Same (a b : List ℕ) := ∀ k : ℕ, a.count k = b.count k

/-- Insert at rank p, starting from the small end. Unmatched row labels
pass through. A match replaces both labels by their successor. -/
inductive Bump : List ℕ → List ℕ → ℕ → ℕ → Prop
  | start (a : List ℕ) : Bump a (0::a) a.length 0
  | pass {a b : List ℕ} {p c : ℕ} (h : Bump a b p c) (x : ℕ) (hne : x ≠ c) :
      Bump (x::a) (x::b) p c
  | hit {a b : List ℕ} {p c : ℕ} (h : Bump a b p c) : Bump (c::a) ((c+1)::b) p (c+1)

theorem partition {w : List ℕ} (h : Ballot w) (j : ℕ) : w.count (j+1) ≤ w.count j := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hold := ih h.1
    by_cases hx : x=j+1
    · subst x
      have hi := h.2.resolve_left (Nat.succ_ne_zero j)
      simpa [List.count_cons] using hi
    · simp [List.count_cons,hx]
      split <;> omega

theorem Bump.bounds {a b p c} (h : Bump a b p c) : p≤a.length ∧ b.length=a.length+1 := by
  induction h with
  | start => simp
  | pass h _ _ ih => simp only [List.length_cons];omega
  | hit h ih => simp only [List.length_cons];omega

theorem Bump.counts {a b p c} (h : Bump a b p c) (k : ℕ) :
    b.count k=a.count k+(if k=c then 1 else 0) := by
  induction h with
  | start a =>
    by_cases h : k=0 <;> simp_all [eq_comm]
  | pass h x hne ih =>
    simp only [List.count_cons]
    omega
  | @hit a b p c h ih =>
    by_cases h1 : k=c <;> by_cases h2 : k=c+1 <;> simp_all [eq_comm]

theorem Bump.ballot {a b p c} (h : Bump a b p c) (ha : Ballot a) : Ballot b := by
  induction h with
  | start a => exact ⟨ha,Or.inl rfl⟩
  | @pass a b p c h x hne ih =>
    refine ⟨ih ha.1,ha.2.imp_right fun hx => ?_⟩
    rw [h.counts x,h.counts (x-1)]
    simp only [if_neg hne,Nat.add_zero]
    split <;> omega
  | @hit a b p c h ih =>
    refine ⟨ih ha.1,Or.inr ?_⟩
    have hp := partition ha.1 c
    simp [h.counts]
    omega

/-- Deterministic forward pass on row labels. -/
def insert : List ℕ → ℕ → List ℕ × ℕ
  | [], _ => ([0],0)
  | x::a,p =>
    if p=a.length+1 then (0::x::a,0)
    else let (b,c) := insert a p
         if x=c then ((c+1)::b,c+1) else (x::b,c)

theorem insert_spec (a : List ℕ) (p : ℕ) (hp : p≤a.length) :
    Bump a (insert a p).1 p (insert a p).2 := by
  induction a with
  | nil =>
    obtain rfl : p=0 := by simpa using hp
    exact Bump.start []
  | cons x a ih =>
    by_cases top : p=a.length+1
    · subst p
      simpa [insert] using Bump.start (x::a)
    · have hp' : p≤a.length := by simp only [List.length_cons] at hp;omega
      have h := ih hp'
      rcases e : insert a p with ⟨b,c⟩
      rw [e] at h
      by_cases he : x=c
      · subst x
        simpa [insert,top,e] using Bump.hit h
      · simpa [insert,top,e,he] using Bump.pass h x he

theorem Bump.forward {a b p c} (h : Bump a b p c) : insert a p=(b,c) := by
  induction h with
  | start a => cases a <;> simp [insert]
  | pass h x hne ih =>
    have hp:=h.bounds.1
    simp [insert,show ¬_= _+1 from Nat.ne_of_lt (Nat.lt_succ_of_le hp),ih,hne]
  | hit h ih =>
    have hp:=h.bounds.1
    simp [insert,show ¬_= _+1 from Nat.ne_of_lt (Nat.lt_succ_of_le hp),ih]

/-- Reverse the last insertion, recovering the previous value word and
the rank of the removed letter. -/
def undo : List ℕ → ℕ → Option (List ℕ × ℕ)
  | [],_ => none
  | x::b,c =>
    if x=c then
      match c with
      | 0 => some (b,b.length)
      | d+1 => (undo b d).map (fun z => (d::z.1,z.2))
    else (undo b c).map (fun z => (x::z.1,z.2))

theorem Bump.backward {a b p c} (h : Bump a b p c) : undo b c=some (a,p) := by
  induction h with
  | start a => simp [undo]
  | pass h x hne ih => simp [undo,hne,ih]
  | hit h ih => simp [undo,ih]

theorem unbump (b : List ℕ) (c : ℕ) (hb : Ballot b) (hc : Corner b c) :
    ∃ a p, Ballot a ∧ Bump a b p c := by
  induction b generalizing c with
  | nil => simp [Corner] at hc
  | cons x b ih =>
    by_cases he : x=c
    · subst x
      cases c with
      | zero => exact ⟨b,b.length,hb.1,Bump.start _⟩
      | succ d =>
        have hd : Corner b d := by
          simpa [Corner] using hb.2.resolve_left (Nat.succ_ne_zero _)
        obtain ⟨a,p,ha,h⟩ := ih d hb.1 hd
        refine ⟨d::a,p,⟨ha,?_⟩,Bump.hit h⟩
        cases d with
        | zero => exact Or.inl rfl
        | succ j =>
          right
          have hi := partition hb.1 j
          rw [h.counts (j+1),h.counts j] at hi
          simpa using hi
    · have hc' : Corner b c := by
        unfold Corner at hc ⊢
        simp only [List.count_cons,beq_iff_eq,he,if_false,Nat.add_zero] at hc
        split at hc <;> omega
      obtain ⟨a,p,ha,h⟩ := ih c hb.1 hc'
      refine ⟨x::a,p,⟨ha,?_⟩,Bump.pass h x he⟩
      rcases hb.2 with hx|hx
      · exact Or.inl hx
      · right
        by_cases hx0 : x=0
        · simp [hx0] at hx
        by_cases hadj : x=c+1
        · subst x
          unfold Corner at hc
          simp [h.counts] at hc
          simpa using hc
        · have hpred : x-1≠c := by omega
          simpa [h.counts,he,hpred] using hx

theorem bound_of_mem {w : List ℕ} (h : Ballot w) {x : ℕ} (hx : x∈w) : x<w.length := by
  induction w generalizing x with
  | nil => simp at hx
  | cons y w ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · cases x with
      | zero => simp
      | succ j =>
        have hj := h.2.resolve_left (Nat.succ_ne_zero j)
        have hp : 0<w.count j := by
          simp only [Nat.succ_sub_one] at hj
          omega
        have hi := ih h.1 (List.count_pos_iff.mp hp)
        simp only [List.length_cons]
        omega
    · exact (ih h.1 hx).trans (by simp)

theorem Bump.record_ballot {a b p c q} (h : Bump a b p c) (hb : Ballot b)
    (hq : Ballot q) (hs : Same a q) : Ballot (c::q) := by
  refine ⟨hq,?_⟩
  cases c with
  | zero => exact Or.inl rfl
  | succ d =>
    right
    have hi := partition hb d
    simp [h.counts] at hi
    simpa only [Nat.succ_sub_one,← hs (d+1),← hs d] using hi

theorem Bump.record_same {a b p c q} (h : Bump a b p c) (hs : Same a q) : Same b (c::q) := by
  intro k
  by_cases hk : c=k <;> simp_all [h.counts,Same,eq_comm]

theorem Bump.remove_same {a b p c q} (h : Bump a b p c) (hs : Same b (c::q)) :
    Same a q := by
  intro k
  have he := hs k
  rw [h.counts] at he
  by_cases hk : c=k <;> simpa [List.count_cons,hk,eq_comm] using he

abbrev BW (n : ℕ) := {w : List ℕ // w.length=n ∧ Ballot w}

private def bv {n} (w : BW n) (i : Fin n) : Fin n :=
  let k := w.val[i.val]'(w.property.1.symm ▸ i.isLt)
  ⟨k,w.property.1 ▸ bound_of_mem w.property.2 (List.getElem_mem _)⟩

noncomputable instance bwFintype (n : ℕ) : Fintype (BW n) :=
  Fintype.ofInjective (@bv n) (by
    intro w v he
    apply Subtype.ext
    apply List.ext_getElem (w.property.1.trans v.property.1.symm)
    intro i hi _
    let j : Fin n := ⟨i,w.property.1 ▸ hi⟩
    exact congrArg (fun f : Fin n→Fin n => (f j).val) he)

abbrev Table (n : ℕ) := {z : BW n × BW n // Same z.1.val z.2.val}

noncomputable instance tableFintype (n : ℕ) : Fintype (Table n) := by
  classical
  unfold Table
  infer_instance

def addTable {n} (z : Table n) (p : Fin (n+1)) : Table (n+1) :=
  let a := z.val.1.val
  let q := z.val.2.val
  have hp : p.val≤a.length := by rw [show a.length=n from z.val.1.property.1];exact Nat.le_of_lt_succ p.isLt
  let h := insert_spec a p.val hp
  let b := (insert a p.val).1
  let c := (insert a p.val).2
  have hb : Ballot b := h.ballot z.val.1.property.2
  ⟨(⟨b,h.bounds.2.trans (congrArg (·+1) z.val.1.property.1),hb⟩,
    ⟨c::q,congrArg (·+1) z.val.2.property.1,h.record_ballot hb z.val.2.property.2 z.property⟩),
    h.record_same z.property⟩

theorem addTable_inj {n} {u v : Table n} {p q : Fin (n+1)}
    (he : addTable u p=addTable v q) : u=v ∧ p=q := by
  have hA := congrArg (fun z : Table (n+1) => z.val.1.val) he
  have hR := congrArg (fun z : Table (n+1) => z.val.2.val) he
  change (insert u.val.1.val p.val).1 = (insert v.val.1.val q.val).1 at hA
  change (insert u.val.1.val p.val).2 :: u.val.2.val = (insert v.val.1.val q.val).2 :: v.val.2.val at hR
  obtain ⟨hC,hQ⟩ := List.cons.inj hR
  have hPu := (insert_spec u.val.1.val p.val (u.val.1.property.1.symm ▸ Nat.le_of_lt_succ p.isLt)).backward
  have hPv := (insert_spec v.val.1.val q.val (v.val.1.property.1.symm ▸ Nat.le_of_lt_succ q.isLt)).backward
  rw [hA,hC,hPv] at hPu
  obtain ⟨hP,hp⟩ := Prod.mk.inj (Option.some.inj hPu)
  exact ⟨Subtype.ext (Prod.ext (Subtype.ext hP.symm) (Subtype.ext hQ)),Fin.ext hp.symm⟩

theorem addTable_surj {n} (z : Table (n+1)) : ∃ a p, addTable a p=z := by
  obtain ⟨⟨⟨b,hb,bb⟩,⟨r,hr,br⟩⟩,hs⟩ := z
  cases r with
  | nil => simp at hr
  | cons c q =>
    have hq : q.length=n := by simpa using hr
    have hc : Corner b c := by
      change Same b (c::q) at hs
      unfold Corner
      rw [hs,hs]
      have hi := partition br.1 c
      simp
      omega
    obtain ⟨a,p,ba,h⟩ := unbump b c bb hc
    have la : a.length=n := by have hlen:=h.bounds.2;omega
    let old : Table n := ⟨(⟨a,la,ba⟩,⟨q,hq,br.1⟩),h.remove_same hs⟩
    let j : Fin (n+1) := ⟨p,by have hv:=h.bounds.1;omega⟩
    refine ⟨old,j,Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · change (insert a p).1=b
      rw [h.forward]
    · change (insert a p).2::q=c::q
      rw [h.forward]

theorem table_card (n : ℕ) : Fintype.card (Table n)=n.factorial := by
  induction n with
  | zero =>
    let t : Table 0 := ⟨(⟨[],rfl,trivial⟩,⟨[],rfl,trivial⟩),fun _ => rfl⟩
    have hu (x : Table 0) : x=t := Subtype.ext (Prod.ext
      (Subtype.ext (List.eq_nil_of_length_eq_zero x.val.1.property.1))
      (Subtype.ext (List.eq_nil_of_length_eq_zero x.val.2.property.1)))
    exact Fintype.card_eq_one_iff.mpr ⟨t,hu⟩
  | succ n ih =>
    let e : Table n × Fin (n+1) ≃ Table (n+1) :=
      Equiv.ofBijective (fun z => addTable z.1 z.2) ⟨by
        rintro ⟨u,p⟩ ⟨v,q⟩ h
        exact Prod.ext (addTable_inj h).1 (addTable_inj h).2,by
        intro z
        obtain ⟨a,p,he⟩ := addTable_surj z
        exact ⟨(a,p),he⟩⟩
    rw [←Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,ih,Nat.factorial_succ,Nat.mul_comm]

end RankWord

namespace RankWord

/-- Number of first-row labels among the k smallest ranks. -/
def low (w : List ℕ) (k : ℕ) := (w.drop (w.length-k)).count 0

@[simp] theorem low_full (w : List ℕ) : low w w.length=w.count 0 := by simp [low]

theorem low_le_all (w : List ℕ) (k : ℕ) : low w k≤w.count 0 := by
  have he:=congrArg (List.count 0) (List.take_append_drop (w.length-k) w)
  simp only [List.count_append] at he
  unfold low
  omega

theorem low_cons (x : ℕ) (w : List ℕ) {k : ℕ} (hk : k≤w.length) : low (x::w) k=low w k := by
  unfold low
  have he : (x::w).length-k=(w.length-k)+1 := by simp only [List.length_cons];omega
  rw [he]
  rfl

theorem Bump.zero_iff {a b p c} (h : Bump a b p c) : c=0 ↔ low a p=a.count 0 := by
  induction h with
  | start a => simp
  | @pass a b p c h x hne ih =>
    rw [low_cons _ _ h.bounds.1]
    by_cases hx : x=0
    · subst x
      have hc := Ne.symm hne
      have hl := low_le_all a p
      simp [hc]
      omega
    · simpa [List.count_cons,hx] using ih
  | @hit a b p c h ih =>
    rw [low_cons _ _ h.bounds.1]
    have hl:=low_le_all a p
    by_cases hc : c=0
    · subst c
      simp
      omega
    · have ne := mt ih.mpr hc
      simp [hc,ne]

theorem Bump.total_row {a b p c} (h : Bump a b p c) :
    b.count 0=max (a.count 0) (low a p+1) := by
  rw [h.counts]
  have hz:=h.zero_iff
  have hl:=low_le_all a p
  split <;> omega

private theorem profile_full {a b p c} (h : Bump a b p c) :
    low b b.length = if b.length≤p then low a b.length
                      else max (low a (b.length-1)) (low a p+1) := by
  have hp:=h.bounds.1
  rw [low_full,h.bounds.2,if_neg (by omega),Nat.add_sub_cancel,low_full,h.total_row]

private theorem profile_extend {a b p c x y d} (h : Bump a b p c)
    (hh : Bump (x::a) (y::b) p d)
    (ih : ∀ k, k≤b.length → low b k=if k≤p then low a k else max (low a (k-1)) (low a p+1))
    (k : ℕ) (hk : k≤(y::b).length) :
    low (y::b) k=if k≤p then low (x::a) k else max (low (x::a) (k-1)) (low (x::a) p+1) := by
  by_cases htop : k=(y::b).length
  · exact htop ▸ profile_full hh
  have hsmall : k≤b.length := by simp only [List.length_cons] at hk htop;omega
  rw [low_cons _ _ hsmall,ih k hsmall]
  have hp:=h.bounds.1
  have hb:=h.bounds.2
  by_cases hkp : k≤p
  · simp only [if_pos hkp,low_cons x a (hkp.trans hp)]
  · simp only [if_neg hkp,low_cons x a hp,low_cons x a (show k-1≤a.length by omega)]

theorem Bump.profile {a b p c} (h : Bump a b p c) (k : ℕ) (hk : k≤b.length) :
    low b k=if k≤p then low a k else max (low a (k-1)) (low a p+1) := by
  induction h generalizing k with
  | start a =>
    by_cases hp : k≤a.length
    · simp only [if_pos hp,low_cons _ _ hp]
    · have he : k=(0::a).length := by simp only [List.length_cons] at hk ⊢;omega
      exact he ▸ profile_full (Bump.start a)
  | pass h x he ih => exact profile_extend h (Bump.pass h x he) ih k hk
  | hit h ih => exact profile_extend h (Bump.hit h) ih k hk

/-- Number of letters strictly below a threshold. -/
def below (w : List ℕ) (t : ℕ) := (w.filter (fun x => decide (x<t))).length

theorem below_le (w : List ℕ) (t : ℕ) : below w t≤w.length := List.length_filter_le _ _

theorem below_mono (w : List ℕ) {x y : ℕ} (h : x≤y) : below w x≤below w y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hx : a<x <;> by_cases hy : a<y <;> simp_all [below] <;> omega

theorem below_strict (w : List ℕ) {x y : ℕ} (hx : x ∈ w) (h : x<y) : below w x<below w y := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · have hle := below_mono w h.le
      simpa [below,h] using (Nat.lt_succ_of_le hle)
    · have hi:=ih hx
      by_cases hax : a<x <;> by_cases hay : a<y <;> simp_all [below] <;> omega

theorem below_perm {w v : List ℕ} (he : w.Perm v) (t : ℕ) : below w t=below v t :=
  (he.filter _).length_eq

/-- The pair of words associated to values arriving in reverse list order. -/
def raw : List ℕ → List ℕ × List ℕ
  | [] => ([],[])
  | x::u =>
    let (p,q) := raw u
    let (b,c) := insert p (below u x)
    (b,c::q)

theorem raw_valid (w : List ℕ) :
    (raw w).1.length=w.length ∧ (raw w).2.length=w.length ∧
      Ballot (raw w).1 ∧ Ballot (raw w).2 ∧ Same (raw w).1 (raw w).2 := by
  induction w with
  | nil => exact ⟨rfl,rfl,trivial,trivial,fun _ => rfl⟩
  | cons x u ih =>
    obtain ⟨hp,hq,bp,bq,hs⟩:=ih
    have h := insert_spec (raw u).1 (below u x) (hp.symm ▸ below_le u x)
    have hb:=h.ballot bp
    exact ⟨h.bounds.2.trans (congrArg (·+1) hp),congrArg (·+1) hq,hb,h.record_ballot hb bq hs,h.record_same hs⟩

theorem raw_inj_perm {w v : List ℕ} (perm : w.Perm v) (he : raw w=raw v) : w=v := by
  induction w generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero (by simpa using perm.length_eq.symm)).symm
  | cons x u ih =>
    cases v with
    | nil => simp at perm
    | cons y v =>
      let xP := (raw u).1
      let yP := (raw v).1
      let xp := below u x
      let yp := below v y
      have hc : (insert xP xp).2 :: (raw u).2 = (insert yP yp).2 :: (raw v).2 := congrArg Prod.snd he
      obtain ⟨hk,hq⟩:=List.cons.inj hc
      have hp : (insert xP xp).1=(insert yP yp).1 := congrArg (fun z : List ℕ × List ℕ => z.1) he
      have hx := (insert_spec xP xp ((raw_valid u).1.symm ▸ below_le u x)).backward
      have hy := (insert_spec yP yp ((raw_valid v).1.symm ▸ below_le v y)).backward
      rw [hp,hk,hy] at hx
      obtain ⟨hP,hp'⟩:=Prod.mk.inj (Option.some.inj hx)
      have hr : below (x::u) x=below (x::u) y := by
        rw [below_perm perm y]
        simpa [xp,yp,below] using hp'.symm
      have hxy : x=y := by
        rcases lt_trichotomy x y with hh|hh|hh
        · exact ((below_strict _ (List.mem_cons_self) hh).ne hr).elim
        · exact hh
        · exact ((below_strict _ (perm.symm.subset List.mem_cons_self) hh).ne hr.symm).elim
      subst y
      rw [ih (List.Perm.cons_inv perm) (Prod.ext hP.symm hq)]

end RankWord

namespace RankWord

/-- A decreasing sublist of a time-reversed word using values below t. -/
def Sizes (w : List ℕ) (t : ℕ) : Set ℕ :=
  {k | ∃ s : List ℕ, s.Sublist w ∧ s.Pairwise (· > ·) ∧ (∀ x ∈ s, x<t) ∧ s.length=k}

noncomputable def longest (w : List ℕ) (t : ℕ) := sSup (Sizes w t)

private theorem sizes_nonempty (w : List ℕ) (t : ℕ) : (Sizes w t).Nonempty :=
  ⟨0,[],List.nil_sublist _,List.Pairwise.nil,by simp,rfl⟩

private theorem sizes_bounded (w : List ℕ) (t : ℕ) : BddAbove (Sizes w t) := by
  refine ⟨w.length,?_⟩
  rintro _ ⟨s,hs,_,_,rfl⟩
  exact hs.length_le

theorem longest_attained (w : List ℕ) (t : ℕ) : longest w t ∈ Sizes w t :=
  Nat.sSup_mem (sizes_nonempty _ _) (sizes_bounded _ _)

theorem le_longest {w : List ℕ} {t k : ℕ} (h : k∈Sizes w t) : k≤longest w t :=
  le_csSup (sizes_bounded _ _) h

private theorem old_le_head (u : List ℕ) (x t : ℕ) : longest u t≤longest (x::u) t := by
  obtain ⟨s,hs,pw,hb,he⟩:=longest_attained u t
  exact le_longest ⟨s,hs.cons x,pw,hb,he⟩

theorem longest_step (u : List ℕ) (x t : ℕ) :
    longest (x::u) t = if x<t then max (longest u t) (longest u x+1) else longest u t := by
  apply le_antisymm
  · obtain ⟨s,hs,pw,hb,he⟩:=longest_attained (x::u) t
    rcases List.sublist_cons_iff.mp hs with h|⟨v,rfl,h⟩
    · have hL := le_longest (w:=u) (t:=t) ⟨s,h,pw,hb,he⟩
      split <;> omega
    · have hx := hb x List.mem_cons_self
      rw [if_pos hx]
      have hP := List.pairwise_cons.mp pw
      have hv := le_longest (w:=u) (t:=x) ⟨v,h,hP.2,hP.1,rfl⟩
      simp only [List.length_cons] at he
      omega
  · have hold:=old_le_head u x t
    split_ifs with hx
    · refine max_le hold ?_
      obtain ⟨v,hv,pw,hb,he⟩:=longest_attained u x
      refine le_longest ⟨x::v,hv.cons_cons x,List.pairwise_cons.mpr ⟨hb,pw⟩,?_,by simp [he]⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hx
      · exact (hb _ ha).trans hx
    · exact hold

theorem longest_counts (w : List ℕ) (t : ℕ) :
    longest w t = low (raw w).1 (below w t) := by
  induction w generalizing t with
  | nil =>
    obtain ⟨s,hs,_,_,he⟩:=longest_attained [] t
    have hl:=hs.length_le
    simpa [raw,below,low] using (show longest [] t=0 by simp only [List.length_nil] at hl;omega)
  | cons x u ih =>
    have a := (raw_valid u).1
    have spec:=insert_spec (raw u).1 (below u x) (a.symm ▸ below_le u x)
    have hh : below (x::u) t≤(insert (raw u).1 (below u x)).1.length := by
      rw [spec.bounds.2,a]
      exact below_le _ _
    have profile:=spec.profile _ hh
    change longest (x::u) t=low (insert (raw u).1 (below u x)).1 (below (x::u) t)
    rw [profile,longest_step,ih t,ih x]
    by_cases h : x<t
    · have hle := below_mono u h.le
      have hv : below (x::u) t=below u t+1 := by simp [below,h]
      simp [h,hv,show ¬below u t+1≤below u x by omega]
    · have hle := below_mono u (le_of_not_gt h)
      have hv : below (x::u) t=below u t := by simp [below,h]
      simp [h,hv,hle]

theorem full_row {w : List ℕ} {t : ℕ} (hall : ∀ x ∈ w, x<t) :
    longest w t = (raw w).1.count 0 := by
  rw [longest_counts]
  have he : below w t=w.length := by
    unfold below
    rw [List.filter_eq_self.mpr (by intro x hx; exact decide_eq_true (hall x hx))]
  rw [he,← (raw_valid w).1,low_full]

end RankWord

namespace RankWord

/-- Only row counts arising from lattice words of the prescribed size. -/
def Shape (n : ℕ) := Set.range (fun w : BW n => fun k : ℕ => w.val.count k)

def shapeOf {n} (w : BW n) : Shape n := ⟨fun k => w.val.count k,⟨w,rfl⟩⟩

noncomputable instance shapesFinite (n : ℕ) : Fintype (Shape n) := by
  have hs : Function.Surjective (@shapeOf n) := by
    rintro ⟨_,w,rfl⟩
    exact ⟨w,rfl⟩
  letI : Finite (Shape n) := Finite.of_surjective _ hs
  exact Fintype.ofFinite _

abbrev Fiber {n : ℕ} (s : Shape n) := { w : BW n // shapeOf w=s }

noncomputable instance fiberFinite {n} (s : Shape n) : Fintype (Fiber s) := by
  classical
  unfold Fiber
  infer_instance

private def pairFibers (n : ℕ) : Table n ≃ Σ s : Shape n, Fiber s × Fiber s where
  toFun z := ⟨shapeOf z.val.1,⟨z.val.1,rfl⟩,⟨z.val.2,Subtype.ext (funext fun k => (z.property k).symm)⟩⟩
  invFun z := ⟨(z.2.1.val,z.2.2.val),fun k =>
    congrArg (fun s : Shape n => s.val k) (z.2.1.property.trans z.2.2.property.symm)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s,⟨u,hu⟩,⟨v,hv⟩⟩
    subst s
    rfl

theorem squared_dimensions (n : ℕ) :
    (∑ s : Shape n, (Fintype.card (Fiber s))^2)=n.factorial := by
  have h := Fintype.card_congr (pairFibers n)
  rw [table_card,Fintype.card_sigma] at h
  simpa only [Fintype.card_prod,pow_two] using h.symm

def zeros {n} (w : BW n) : BW (n+2) :=
  ⟨0::0::w.val,by simp [w.property.1],⟨⟨w.property.2,Or.inl rfl⟩,Or.inl rfl⟩⟩

theorem zeros_count {n} (w : BW n) (k : ℕ) :
    (zeros w).val.count k=w.val.count k+(if k=0 then 2 else 0) := by
  by_cases hk : k=0
  · subst k
    simp [zeros]
  · simp [zeros,hk,Ne.symm hk]

def growShape {n} (s : Shape n) : Shape (n+2) :=
  ⟨fun k => s.val k + (if k=0 then 2 else 0),by
    obtain ⟨w,hw⟩ := s.property
    refine ⟨zeros w,funext fun k => ?_⟩
    have hval : w.val.count k=s.val k := congrFun hw k
    rw [← hval]
    exact zeros_count w k⟩

theorem growShape_inj {n} : Function.Injective (@growShape n) := by
  intro s t h
  apply Subtype.ext
  funext k
  exact Nat.add_right_cancel (congrArg (fun z : Shape (n+2) => z.val k) h)

@[simp] theorem shape_zeros {n} (w : BW n) : shapeOf (zeros w)=growShape (shapeOf w) := by
  apply Subtype.ext
  funext k
  exact zeros_count w k

abbrev GrowthPairs (n : ℕ) := Σ s : Shape n, Fiber s × Fiber (growShape s)

theorem growth_card_bound (n : ℕ) :
    (Fintype.card (GrowthPairs n))^2 ≤ n.factorial*(n+2).factorial := by
  classical
  let f := fun s : Shape n => Fintype.card (Fiber s)
  let g := fun s : Shape n => Fintype.card (Fiber (growShape s))
  have he : Fintype.card (GrowthPairs n)=∑ s : Shape n, f s*g s := by
    rw [Fintype.card_sigma]
    simp only [f,g,Fintype.card_prod]
  have hs : (∑ s : Shape n, g s^2)≤(n+2).factorial := by
    rw [←squared_dimensions (n+2)]
    let e : Shape n ↪ Shape (n+2) := ⟨growShape,growShape_inj⟩
    have hi := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
      (f := fun s : Shape (n+2) => Fintype.card (Fiber s)^2) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_map] at hi
    exact hi
  rw [he]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
  change (∑ s : Shape n, Fintype.card (Fiber s)^2)*_≤_
  rw [squared_dimensions]
  exact Nat.mul_le_mul_left _ hs

end RankWord

namespace OMA.LISRankGrowth
open OMA.S_mo_510614 RankWord
open scoped BigOperators

private abbrev flipVal {n} (π : Equiv.Perm (Fin n)) (i : Fin n) := (π i).rev.val

private lemma chain_iff {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) :
    (l.map (flipVal π)).Pairwise (· > ·) ↔ IsInc π l.toFinset := by
  rw [List.pairwise_map]
  constructor
  · intro h i hi j hj hij
    obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hi)
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hj)
    have hab : a<b := by
      rcases lt_trichotomy a b with h|h|h
      · exact h
      · cases h
        exact (lt_irrefl _ hij).elim
      · exact (lt_asymm hij ((List.pairwise_iff_get.mp hl) b a h)).elim
    exact Fin.rev_lt_rev.mp (List.pairwise_iff_get.mp h a b hab)
  · intro h
    apply hl.imp_of_mem
    intro a b ha hb hab
    exact Fin.rev_lt_rev.mpr (h a (List.mem_toFinset.mpr ha) b (List.mem_toFinset.mpr hb) hab)

private noncomputable def score {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n)) :=
  sSup {k : ℕ | ∃ T : Finset (Fin n), IsInc π T ∧ (∀ i∈T, i∈l) ∧ T.card=k}

private lemma row_score {n} (π : Equiv.Perm (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) : (raw (l.map (flipVal π))).1.count 0=score π l := by
  classical
  let w := l.map (flipVal π)
  have hall (x : ℕ) (hx : x∈w) : x<n := by
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
    exact (π i).rev.isLt
  change (raw w).1.count 0=_
  rw [← full_row hall]
  have hn : l.Nodup := hl.imp (fun h => ne_of_lt h)
  unfold score
  apply le_antisymm
  · obtain ⟨s,hs,hinc,_,hlen⟩:=longest_attained w n
    apply le_csSup (show BddAbove _ from ⟨n,by rintro _ ⟨T,_,_,rfl⟩;simpa using T.card_le_univ⟩)
    obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
    exact ⟨t.toFinset,(chain_iff π t (hl.sublist ht)).mp hinc,
      fun i hi => ht.subset (List.mem_toFinset.mp hi),
      (List.toFinset_card_of_nodup (ht.nodup hn)).trans (by simpa using hlen)⟩
  · apply csSup_le
    · exact ⟨0,∅,by simp [IsInc],by simp,rfl⟩
    rintro _ ⟨T,hT,hsub,rfl⟩
    let t := l.filter (fun i => decide (i∈T))
    have ht : t.Sublist l := List.filter_sublist
    have he : t.toFinset=T := by
      ext i
      simp only [t,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun hi => ⟨hsub i hi,hi⟩⟩
    have hmap : (t.map (flipVal π)).Sublist w := ht.map _
    apply le_longest (w:=w) (t:=n)
    exact ⟨_,hmap,(chain_iff π t (hl.sublist ht)).mpr (he.symm ▸ hT),
      fun x hx => hall x (hmap.subset hx),by
        rw [List.length_map,←List.toFinset_card_of_nodup (ht.nodup hn),he]⟩

private def tailPos (n : ℕ) := (List.finRange n).map (fun i => i.succ.succ)

private lemma all_eq (n : ℕ) :
    List.finRange (n+2) = 0::(0 : Fin (n+1)).succ::tailPos n := by
  unfold tailPos
  rw [@List.finRange_succ (n+1), @List.finRange_succ n]
  simp [List.map_map,Function.comp_def]

private lemma mem_tail {n} (i : Fin (n+2)) : i∈tailPos n ↔ 2 ≤ i.val := by
  induction i using Fin.cases with
  | zero => simp [tailPos]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      simp only [tailPos,List.mem_map,List.mem_finRange,true_and,
        Fin.val_succ,Fin.val_zero,Nat.zero_add,Nat.reduceLeDiff,iff_false,not_exists]
      intro x he
      have hv := congrArg Fin.val he
      simp at hv
    | succ j => simp [tailPos]

private def word {n} (π : Equiv.Perm (Fin (n+2))) := (List.finRange (n+2)).map (flipVal π)
private def small {n} (π : Equiv.Perm (Fin (n+2))) := (tailPos n).map (flipVal π)

private lemma word_split {n} (π : Equiv.Perm (Fin (n+2))) :
    word π = flipVal π 0::flipVal π (0 : Fin (n+1)).succ::small π := by
  simp [word,small,all_eq]

private lemma small_length {n} (π : Equiv.Perm (Fin (n+2))) : (small π).length=n := by
  simp [small,tailPos]

private lemma word_length {n} (π : Equiv.Perm (Fin (n+2))) : (word π).length=n+2 := by
  simp [word]

private lemma row_full {n} (π : Equiv.Perm (Fin (n+2))) : (raw (word π)).1.count 0=lis π := by
  rw [word,row_score _ _ (List.pairwise_lt_finRange _)]
  simp [score,lis]

private noncomputable def afterTwo {n} (π : Equiv.Perm (Fin (n+2))) : ℕ :=
  sSup {k : ℕ | ∃ T : Finset (Fin (n+2)), IsInc π T ∧ (∀ i∈T, 2 ≤ i.val) ∧ T.card=k}

private lemma row_small {n} (π : Equiv.Perm (Fin (n+2))) :
    (raw (small π)).1.count 0=afterTwo π := by
  have hmono : (tailPos n).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact (List.pairwise_lt_finRange n).imp (fun h =>
      Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr h))
  rw [small,row_score _ _ hmono]
  simp only [score,afterTwo,mem_tail]

private lemma word_perm {n} (π : Equiv.Perm (Fin (n+2))) : (word π).Perm (List.range (n+2)) := by
  have hi : Function.Injective (flipVal π) := fun i j h =>
    π.injective (Fin.rev_involutive.injective (Fin.ext h))
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hi) List.nodup_range).mpr
  intro z
  simp only [List.mem_map,List.mem_finRange,true_and,List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (π i).rev.isLt
  · intro hz
    let i : Fin (n+2) := ⟨z,hz⟩
    exact ⟨π.symm i.rev,by simp [flipVal,i]⟩

private lemma word_inj {n} : Function.Injective (@word n) := by
  intro π σ he
  apply Equiv.ext
  intro i
  have h : flipVal π i=flipVal σ i := List.map_inj_left.mp he i (List.mem_finRange i)
  exact Fin.rev_involutive.injective (Fin.ext h)

private def label (x : ℕ) (u : List ℕ) := (insert (raw u).1 (below u x)).2

private lemma row_succ (x : ℕ) (u : List ℕ) :
    (raw (x::u)).1.count 0=(raw u).1.count 0+(if label x u=0 then 1 else 0) := by
  have h := (insert_spec (raw u).1 (below u x) ((raw_valid u).1.symm ▸ below_le u x)).counts 0
  change (RankWord.insert (raw u).1 (below u x)).1.count 0=
    (raw u).1.count 0+(if (RankWord.insert (raw u).1 (below u x)).2=0 then 1 else 0)
  by_cases hz : (RankWord.insert (raw u).1 (below u x)).2=0
  · rw [if_pos hz]
    rwa [if_pos hz.symm] at h
  · rw [if_neg hz]
    rwa [if_neg (Ne.symm hz)] at h

private lemma double_growth {a b : ℕ} {u : List ℕ}
    (h : (raw (a::b::u)).1.count 0=(raw u).1.count 0+2) :
    (raw (a::b::u)).2=0::0::(raw u).2 := by
  rw [row_succ,row_succ] at h
  change label a (b::u)::label b u::(raw u).2 = _
  by_cases h1 : label a (b::u)=0 <;> by_cases h2 : label b u=0 <;> simp_all

private abbrev Event (n : ℕ) := {π : Equiv.Perm (Fin (n+2)) // afterTwo π+2=lis π}

private lemma event_record {n} (x : Event n) :
    (raw (word x.val)).2=0::0::(raw (small x.val)).2 := by
  have he : (raw (word x.val)).1.count 0 = (raw (small x.val)).1.count 0+2 := by
    rw [row_full,row_small]
    exact x.property.symm
  rw [word_split] at he ⊢
  exact double_growth he

private def encode {n} (x : Event n) : GrowthPairs n :=
  let old := raw (small x.val)
  let full := raw (word x.val)
  let h₁ := raw_valid (small x.val)
  let h₂ := raw_valid (word x.val)
  let q : BW n := ⟨old.2,h₁.2.1.trans (small_length _),h₁.2.2.2.1⟩
  let p : BW (n+2) := ⟨full.1,h₂.1.trans (word_length _),h₂.2.2.1⟩
  have hs : shapeOf p = growShape (shapeOf q) := by
    rw [← shape_zeros]
    apply Subtype.ext
    funext k
    change full.1.count k=(0::0::old.2).count k
    rw [h₂.2.2.2.2 k,event_record x]
  ⟨shapeOf q,⟨q,rfl⟩,⟨p,hs⟩⟩

private lemma encode_inj {n} : Function.Injective (@encode n) := by
  intro x y he
  have hq : (raw (small x.val)).2=(raw (small y.val)).2 :=
    congrArg (fun z : GrowthPairs n => z.2.1.val.val) he
  have hp : (raw (word x.val)).1=(raw (word y.val)).1 :=
    congrArg (fun z : GrowthPairs n => z.2.2.val.val) he
  have hq' : (raw (word x.val)).2=(raw (word y.val)).2 := by rw [event_record x,event_record y,hq]
  exact Subtype.ext (word_inj (raw_inj_perm ((word_perm x.val).trans (word_perm y.val).symm) (Prod.ext hp hq')))

theorem tableaux_bound : OMA.LISFiniteBound.H2 := by
  classical
  intro n
  let G := Finset.univ.filter (fun π : Equiv.Perm (Fin (n+2)) => afterTwo π+2=lis π)
  have he : Fintype.card (Event n)=G.card := Fintype.card_of_subtype G (by intro π; simp [G])
  have h := Fintype.card_le_of_injective (@encode n) encode_inj
  rw [he] at h
  have hd := (Nat.pow_le_pow_left h 2).trans (growth_card_bound n)
  apply le_trans _ hd
  apply Nat.le_of_eq
  congr 3

end OMA.LISRankGrowth

theorem OMA.solution : OMA.R_mo_510614_R1.H2 :=
  OMA.LISFiniteBound.main OMA.LISPrefixes.pairs_bound OMA.LISRankGrowth.tableaux_bound
