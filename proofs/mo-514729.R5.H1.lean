import OMAReductions.R_mo_514729_R5

-- Credit: @mjkang-estrella
-- Two-path formulation by @manolosake, reduction R5.
-- https://github.com/lefttosolve2/open-math-agents/blob/e516269166fc9fca0f8f0cf8252a3f60e8a45a8f/reductions/mo-514729.R5.lean#L703-L718
-- Original question by Jörg Neunhäuserer, https://mathoverflow.net/questions/514729

open Finset OMA.S_mo_514729
namespace TwoPath
noncomputable section
abbrev Mask := Finset ℕ
abbrev Diff := Mask × Mask
def cost (w : ℕ → ℕ) (x : Mask) := ∑ j ∈ x, w j
def wt (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => a (n+1) - a n
def prob (p : ℝ) (s x : Mask) := p^(s.card-x.card)*(1-p)^x.card
def fib (w : ℕ → ℕ) (s : Mask) (i : ℕ) :=
  s.powerset.filter fun x => cost w x = i

lemma totalCost (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 2) (n : ℕ) :
    cost (wt a) (range (n+1)) + 1 = a n := by
  unfold cost
  induction n with
  | zero => simp [wt,h0]
  | succ n ih =>
    rw [sum_range_succ, wt]
    have hm : a n < a (n+1) := ha (Nat.lt_succ_self n)
    omega

lemma monoCost (w : ℕ → ℕ) {x s : Mask} (h : x ⊆ s) : cost w x ≤ cost w s :=
  sum_le_sum_of_subset h

lemma probStep (p : ℝ) {s x : Mask} {j : ℕ} (hj : j ∉ s) (hx : x ⊆ s) :
    prob p (insert j s) x = p * prob p s x ∧
    prob p (insert j s) (insert j x) = (1-p) * prob p s x := by
  have h : j ∉ x := fun e => hj (hx e)
  unfold prob
  rw [card_insert_of_notMem hj, card_insert_of_notMem h,
    Nat.succ_sub (Finset.card_le_card hx), Nat.succ_sub_succ_eq_sub, pow_succ, pow_succ]
  constructor <;> ring

lemma norm (s : Mask) (p : ℝ) : ∑ x ∈ s.powerset, prob p s x = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | @insert j s hj ih =>
    rw [sum_powerset_insert hj, ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl ?_) ih
    intro x hx
    obtain ⟨e,f⟩ := probStep p hj (mem_powerset.mp hx)
    rw [e,f]
    ring

lemma massEq (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 2) (p : ℝ) (n i : ℕ) :
    mass a p n i = ∑ x ∈ fib (wt a) (range (n+1)) i, prob p (range (n+1)) x := by
  unfold fib
  rw [sum_filter]
  induction n generalizing i with
  | zero =>
    rw [range_add_one, sum_powerset_insert (by simp)]
    by_cases hi : i = 0
    · simp [hi, mass, cost, wt, prob]
    by_cases hi' : i = 1
    · simp [hi', mass, cost, wt, prob]
    simp [mass, cost, wt, prob, Ne.symm hi, Ne.symm hi', hi, hi']
  | succ n ih =>
    rw [mass, range_add_one, sum_powerset_insert (by simp)]
    simp only [ih, ite_sum_zero, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro x hx
      have sub := mem_powerset.mp hx
      rw [(probStep p (notMem_range_self) sub).1]
      have hx2 := monoCost (wt a) sub
      have := totalCost a ha h0 n
      split_ifs <;> first | ring1 | omega
    · apply sum_congr rfl
      intro x hx
      have sub := mem_powerset.mp hx
      rw [(probStep p (notMem_range_self) sub).2]
      have e : cost (wt a) (insert (n+1) x) = a (n+1)-a n + cost (wt a) x := by
        unfold cost
        rw [sum_insert (fun h => notMem_range_self (sub h)), wt]
      rw [e]
      have hx' := monoCost (wt a) sub
      have ht := totalCost a ha h0 n
      have hm : a n < a (n+1) := ha (Nat.lt_succ_self n)
      split_ifs <;> first | ring1 | omega

def L (x : ℝ) := x * Real.log x
def loss (x y : ℝ) := L (x+y) - L x - L y
lemma Lmul (x y : ℝ) : L (x*y) = x*L y + y*L x := by
  by_cases hx : x = 0
  · simp [hx,L]
  by_cases hy : y = 0
  · simp [hy,L]
  unfold L
  rw [Real.log_mul hx hy]
  ring

lemma scale (t x y : ℝ) : loss (t*x) (t*y) = t*loss x y := by
  unfold loss
  rw [← mul_add,Lmul,Lmul t x,Lmul t y]
  ring

lemma entropyCube (s : Mask) (p : ℝ) :
    ∑ x ∈ s.powerset, L (prob p s x) = -(s.card:ℝ)*Real.binEntropy p := by
  induction s using Finset.induction_on with
  | empty => simp [prob,L]
  | @insert j s hj ih =>
    rw [sum_powerset_insert hj, ← sum_add_distrib]
    calc
      _ = ∑ x ∈ s.powerset, (L (prob p s x) - prob p s x * Real.binEntropy p) := by
        apply sum_congr rfl
        intro x hx
        obtain ⟨e,f⟩ := probStep p hj (mem_powerset.mp hx)
        rw [e,f,Lmul,Lmul (1-p)]
        simp only [Real.binEntropy, Real.log_inv,L]
        ring
      _ = _ := by
        rw [sum_sub_distrib, ← sum_mul, norm, ih,card_insert_of_notMem hj]
        push_cast
        ring

def score (s x : Mask) : ℝ := 2*(x.card:ℝ) - s.card
lemma moment (s : Mask) :
    ∑ x ∈ s.powerset, (score s x)^2 = 2^s.card*(s.card:ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [score]
  | @insert j s hj ih =>
    rw [sum_powerset_insert hj, ← sum_add_distrib]
    calc
      _ = ∑ x ∈ s.powerset, (2*(score s x)^2 + 2) := by
        apply sum_congr rfl
        intro x hx
        have h : j ∉ x := fun t => hj (mem_powerset.mp hx t)
        unfold score
        rw [card_insert_of_notMem hj,card_insert_of_notMem h]
        push_cast
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ih, sum_const, card_powerset, nsmul_eq_mul,
          card_insert_of_notMem hj,pow_succ]
        push_cast
        ring

def pairs (w : ℕ → ℕ) (s : Mask) :=
  (s.powerset ×ˢ s.powerset).filter fun d =>
    Disjoint d.1 d.2 ∧ cost w d.1 = cost w d.2 ∧ Encodable.encode d.1 < Encodable.encode d.2
def out (s : Mask) (d : Diff) := s \ (d.1 ∪ d.2)
def size (d : Diff) := d.1.card + d.2.card

variable {s : Mask} {w : ℕ → ℕ} {d : Diff} {c : Mask}
lemma props (hd : d ∈ pairs w s) :
    d.1 ⊆ s ∧ d.2 ⊆ s ∧ Disjoint d.1 d.2 ∧ cost w d.1 = cost w d.2 ∧
      Encodable.encode d.1 < Encodable.encode d.2 := by
  simpa only [pairs,mem_filter,mem_product,mem_powerset,and_assoc] using hd

lemma parts (hd : d ∈ pairs w s) (hc : c ∈ (out s d).powerset) :
    (d.1 ∪ c) ⊆ s ∧ (d.2 ∪ c) ⊆ s ∧ Disjoint d.1 c ∧ Disjoint d.2 c ∧
    (d.1 ∪ c) \ (d.2 ∪ c) = d.1 ∧ (d.2 ∪ c) \ (d.1 ∪ c) = d.2 ∧
    (d.1 ∪ c) ∩ (d.2 ∪ c) = c := by
  obtain ⟨h,k,e,-⟩ := props hd
  simp only [mem_powerset,out] at hc
  simp only [Finset.subset_iff, Finset.disjoint_left, mem_union,mem_sdiff] at h k e hc
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply Finset.ext | skip
  all_goals simp only [Finset.subset_iff, Finset.disjoint_left, mem_union, mem_inter, mem_sdiff]
  all_goals grind

lemma distinct (hd : d ∈ pairs w s) (hc : c ∈ (out s d).powerset) :
    d.1 ∪ c ≠ d.2 ∪ c := by
  obtain ⟨-, -, -, -, l,r,-⟩ := parts hd hc
  intro h
  have he := (props hd).2.2.2.2
  rw [h] at l r
  exact he.ne (congrArg Encodable.encode (l.symm.trans r))

lemma decompose {x y : Mask} (hx : x ⊆ s) (hy : y ⊆ s) (hw : cost w x = cost w y)
    (hne : x ≠ y) :
    ∃ d ∈ pairs w s, ∃ c ∈ (out s d).powerset, {d.1 ∪ c, d.2 ∪ c} = ({x,y} : Finset Mask) := by
  have left := sdiff_union_inter x y
  have right : y \ x ∪ x ∩ y = y := by rw [inter_comm,sdiff_union_inter]
  wlog h : Encodable.encode (x \ y) < Encodable.encode (y \ x) generalizing x y
  · have e : Encodable.encode (y \ x) < Encodable.encode (x \ y) := by
      refine lt_of_le_of_ne (le_of_not_gt h) ?_
      intro eq
      rw [Encodable.encode_injective eq, left] at right
      exact hne right
    rw [pair_comm x y]
    exact this hy hx hw.symm (Ne.symm hne) (sdiff_union_inter y x) (by rw [inter_comm,sdiff_union_inter]) e
  refine ⟨(x \ y,y \ x),?_,x ∩ y,?_,by simp only [left,right]⟩
  · have l : Disjoint (x \ y) (x ∩ y) := by simp [Finset.disjoint_left]; grind
    have r : Disjoint (y \ x) (x ∩ y) := by simp [Finset.disjoint_left]; grind
    have e : cost w (x \ y) = cost w (y \ x) := by
      have hl := sum_union (f := w) l
      have hr := sum_union (f := w) r
      rw [left] at hl
      rw [right] at hr
      unfold cost at *
      omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hx),
      mem_powerset.mpr (sdiff_subset.trans hy)⟩, by
        change Disjoint (x \ y) (y \ x)
        simp [Finset.disjoint_left]; grind, e,h⟩
  · simp only [mem_powerset,out,Finset.subset_iff,mem_sdiff,mem_union,mem_inter]
    grind

variable {m : ℕ}
structure Good (w : ℕ → ℕ) (s : Mask) (m : ℕ) : Prop where
  bound : ∀ x ∈ s.powerset, cost w x < m
  small : ∀ i < m, (fib w s i).card ≤ 2
  pos : ∀ j, 0 < w j

lemma exactly (g : Good w s m) (hd : d ∈ pairs w s) (hc : c ∈ (out s d).powerset) :
    cost w (d.1 ∪ c) < m ∧ fib w s (cost w (d.1 ∪ c)) = {d.1 ∪ c,d.2 ∪ c} := by
  obtain ⟨a,b,l,r,-⟩ := parts hd hc
  have lt := g.bound _ (mem_powerset.mpr a)
  refine ⟨lt, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · have h := (props hd).2.2.2.1
    unfold cost at h
    simp [fib,insert_subset_iff,a,b,cost,sum_union l,sum_union r,h]
  · rw [card_pair (distinct hd hc)]
    exact g.small _ lt

lemma uniqueRep {e : Diff} {t : Mask}
    (hd : d ∈ pairs w s) (hc : c ∈ (out s d).powerset)
    (he : e ∈ pairs w s) (ht : t ∈ (out s e).powerset)
    (eq : ({d.1 ∪ c,d.2 ∪ c} : Finset Mask) = {e.1 ∪ t,e.2 ∪ t}) :
    d = e ∧ c = t := by
  obtain ⟨-,-,-,-,l,r,b⟩ := parts hd hc
  obtain ⟨-,-,-,-,l',r',b'⟩ := parts he ht
  have x : d.1 ∪ c ∈ ({e.1 ∪ t,e.2 ∪ t} : Finset Mask) := eq ▸ mem_insert_self _ _
  have y : d.2 ∪ c ∈ ({e.1 ∪ t,e.2 ∪ t} : Finset Mask) := by rw [← eq]; simp
  simp only [mem_insert,mem_singleton] at x y
  have ne := distinct hd hc
  rcases x with x|x <;> rcases y with y|y
  · exact (ne (x.trans y.symm)).elim
  · rw [x,y] at l r b
    exact ⟨Prod.ext (l.symm.trans l') (r.symm.trans r'), b.symm.trans b'⟩
  · rw [x,y] at l r
    have h := (props hd).2.2.2.2
    rw [l.symm.trans r', r.symm.trans l'] at h
    exact (not_lt_of_ge h.le (props he).2.2.2.2).elim
  · exact (ne (x.trans y.symm)).elim

lemma regroup (g : Good w s m) (F : Finset Mask → ℝ) :
    (∑ i ∈ range m with (fib w s i).card = 2, F (fib w s i)) =
    ∑ d ∈ pairs w s, ∑ c ∈ (out s d).powerset, F {d.1 ∪ c,d.2 ∪ c} := by
  symm
  rw [sum_sigma']
  apply sum_bij (fun z _ => cost w (z.1.1 ∪ z.2))
  · rintro ⟨d,c⟩ hz
    obtain ⟨hd,hc⟩ := mem_sigma.mp hz
    obtain ⟨l,e⟩ := exactly g hd hc
    exact mem_filter.mpr ⟨mem_range.mpr l,e ▸ card_pair (distinct hd hc)⟩
  · rintro ⟨d,c⟩ hz ⟨e,t⟩ hz' eq
    obtain ⟨hd,hc⟩ := mem_sigma.mp hz
    obtain ⟨he,ht⟩ := mem_sigma.mp hz'
    have h := (exactly g hd hc).2.symm.trans
      ((congrArg (fib w s) eq).trans (exactly g he ht).2)
    obtain ⟨rfl,rfl⟩ := uniqueRep hd hc he ht h
    rfl
  · intro i hi
    obtain ⟨x,y,hne,hxy⟩ := card_eq_two.mp (mem_filter.mp hi).2
    have hx : x ∈ fib w s i := by rw [hxy]; simp
    have hy : y ∈ fib w s i := by rw [hxy]; simp
    simp only [fib,mem_filter,mem_powerset] at hx hy
    obtain ⟨d,hd,c,hc,h⟩ := decompose hx.1 hy.1 (hx.2.trans hy.2.symm) hne
    refine ⟨⟨d,c⟩,mem_sigma.mpr ⟨hd,hc⟩,?_⟩
    have hmem : d.1 ∪ c ∈ fib w s i := by rw [hxy,← h]; simp
    exact (mem_filter.mp hmem).2
  · rintro ⟨d,c⟩ hz
    obtain ⟨hd,hc⟩ := mem_sigma.mp hz
    exact congrArg F (exactly g hd hc).2.symm

lemma lengthEq (hd : d ∈ pairs w s) : (out s d).card + size d = s.card := by
  obtain ⟨a,b,h,-⟩ := props hd
  have sub := Finset.union_subset a b
  unfold out size
  rw [card_sdiff_of_subset sub,← card_union_of_disjoint h,Nat.sub_add_cancel (Finset.card_le_card sub)]

lemma costZero (g : Good w s m) {x : Mask} (h : cost w x = 0) : x = ∅ := by
  by_contra hn
  exact (sum_pos (fun j _ => g.pos j) (Finset.nonempty_iff_ne_empty.mpr hn)).ne' h

lemma minSize (g : Good w s m) (hd : d ∈ pairs w s) : 2 ≤ size d := by
  obtain ⟨-,-,-,h,e⟩ := props hd
  have l : d.1 ≠ ∅ := by
    intro h1
    have h2 := costZero g (x := d.2) (by rw [← h,h1]; simp [cost])
    rw [h1,h2] at e
    exact lt_irrefl _ e
  have r : d.2 ≠ ∅ := by
    intro h2
    exact l (costZero g (by rw [h,h2]; simp [cost]))
  unfold size
  have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr l)
  have hr := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr r)
  omega

lemma spend (g : Good w s m) (f : Mask → ℝ) (hf : ∀ x, 0 ≤ f x) (h0 : 0 < f ∅)
    (b : Diff → ℝ) (hb : ∀ d ∈ pairs w s, ∀ c ∈ (out s d).powerset,
      2 * b d ≤ f (d.1 ∪ c) + f (d.2 ∪ c)) :
    (∑ d ∈ pairs w s, 2 / (2:ℝ)^size d * b d) * 2^s.card < ∑ x ∈ s.powerset, f x := by
  let F (t : Finset Mask) := ∑ x ∈ t, f x
  have hzero : fib w s 0 = {∅} := by
    ext x
    simp only [fib,mem_filter,mem_powerset,mem_singleton]
    exact ⟨fun h => costZero g h.2,fun h => by simp [h,cost]⟩
  have hm := g.bound ∅ (by simp)
  simp [cost] at hm
  calc
    _ ≤ ∑ d ∈ pairs w s, ∑ c ∈ (out s d).powerset, F {d.1 ∪ c,d.2 ∪ c} := by
      rw [sum_mul]
      apply sum_le_sum
      intro d hd
      calc
        _ = ∑ _c ∈ (out s d).powerset, 2*b d := by
          rw [sum_const,nsmul_eq_mul,card_powerset]
          push_cast
          rw [← lengthEq hd,pow_add]
          field_simp
        _ ≤ _ := by
          apply sum_le_sum
          intro c hc
          simpa [F,distinct hd hc] using hb d hd c hc
    _ = _ := (regroup g F).symm
    _ < ∑ i ∈ range m, F (fib w s i) := by
      rw [sum_filter]
      apply sum_lt_sum
      · intro i _
        split
        · exact le_rfl
        · exact sum_nonneg (fun x _ => hf x)
      · exact ⟨0,mem_range.mpr hm, by simp [hzero,F,h0]⟩
    _ = _ := sum_fiberwise_of_maps_to (g := cost w) (fun x hx => mem_range.mpr (g.bound x hx)) f

def delta (d : Diff) : ℝ := (d.1.card:ℝ) - d.2.card
lemma budgets (g : Good w s m) (hs : 0 < s.card) :
    (∑ d ∈ pairs w s, 2 / (2:ℝ)^size d * size d) < s.card ∧
    (∑ d ∈ pairs w s, 2 / (2:ℝ)^size d * (delta d)^2) ≤ (s.card:ℝ) := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast hs
  constructor
  · apply (mul_lt_mul_iff_left₀ (show (0:ℝ) < 2^s.card by positivity)).mp
    have h := spend g (fun _ => s.card) (fun _ => hp.le) hp (fun d => size d) (by
      intro d hd c _
      have e : (size d:ℝ) ≤ s.card := by exact_mod_cast (show size d ≤ s.card by
        have := lengthEq hd
        omega)
      linarith)
    rw [sum_const,card_powerset,nsmul_eq_mul] at h
    push_cast at h
    rwa [mul_comm (s.card:ℝ)]
  · apply le_of_lt
    apply (mul_lt_mul_iff_left₀ (show (0:ℝ) < 2^s.card by positivity)).mp
    rw [mul_comm (s.card:ℝ),← moment]
    apply spend g (fun x => (score s x)^2) (fun _ => sq_nonneg _) (by simp [score]; positivity)
    intro d hd c hc
    obtain ⟨-,-,l,r,-⟩ := parts hd hc
    have h := sq_nonneg (score s (d.1 ∪ c) + score s (d.2 ∪ c))
    unfold score delta at *
    rw [card_union_of_disjoint l,card_union_of_disjoint r] at h ⊢
    push_cast at h ⊢
    linarith only [h]

def gap (p : ℝ) (s : Mask) (t : Finset Mask) :=
  L (∑ x ∈ t, prob p s x) - ∑ x ∈ t, L (prob p s x)
def term (p : ℝ) (d : Diff) :=
  loss (p^d.1.card*(1-p)^d.2.card) (p^d.2.card*(1-p)^d.1.card)

lemma outside (p : ℝ) (hd : d ∈ pairs w s) :
    (∑ c ∈ (out s d).powerset, gap p s {d.1 ∪ c,d.2 ∪ c}) = term p d := by
  calc
    _ = ∑ c ∈ (out s d).powerset, prob p (out s d) c * term p d := by
      apply sum_congr rfl
      intro c hc
      obtain ⟨-,-,l,r,-⟩ := parts hd hc
      have len := lengthEq hd
      unfold size at len
      have le := Finset.card_le_card (mem_powerset.mp hc)
      have h1 : prob p s (d.1 ∪ c) = prob p (out s d) c * (p^d.2.card*(1-p)^d.1.card) := by
        unfold prob
        rw [card_union_of_disjoint l, show s.card - (d.1.card+c.card) =
          (out s d).card - c.card + d.2.card by omega,pow_add,pow_add]
        ring
      have h2 : prob p s (d.2 ∪ c) = prob p (out s d) c * (p^d.1.card*(1-p)^d.2.card) := by
        unfold prob
        rw [card_union_of_disjoint r, show s.card - (d.2.card+c.card) =
          (out s d).card - c.card + d.1.card by omega,pow_add,pow_add]
        ring
      simp only [gap,sum_pair (distinct hd hc),h1,h2,term]
      rw [← scale,loss]
      rw [add_comm (prob p (out s d) c * _)]
      ring
    _ = _ := by rw [← sum_mul,norm,one_mul]

lemma allGaps (g : Good w s m) (p : ℝ) :
    (∑ i ∈ range m, L (∑ x ∈ fib w s i, prob p s x)) =
    (∑ d ∈ pairs w s, term p d) + -(s.card:ℝ)*Real.binEntropy p := by
  have h : (∑ i ∈ range m, gap p s (fib w s i)) = ∑ d ∈ pairs w s, term p d := by
    rw [← sum_filter_of_ne (p := fun i => (fib w s i).card = 2) ?_,regroup g]
    · exact sum_congr rfl (fun _ hd => outside p hd)
    intro i hi hn
    have le := g.small i (mem_range.mp hi)
    by_contra ne
    have h : (fib w s i).card = 0 ∨ (fib w s i).card = 1 := by omega
    apply hn
    rcases h with h | h
    · simp [card_eq_zero.mp h,gap,L]
    · obtain ⟨x,hx⟩ := card_eq_one.mp h
      simp [hx,gap]
  have e : (∑ i ∈ range m, ∑ x ∈ fib w s i, L (prob p s x)) =
      ∑ x ∈ s.powerset, L (prob p s x) :=
    sum_fiberwise_of_maps_to (g := cost w) (fun x hx => mem_range.mpr (g.bound x hx)) _
  unfold gap at h
  rw [sum_sub_distrib,e,entropyCube] at h
  exact sub_eq_iff_eq_add.mp h

lemma goodCube (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 2) (n : ℕ)
    (hf : ∀ i < a n, (2:ℝ)^(n+1) * mass a (1/2) n i ≤ 2) :
    Good (wt a) (range (n+1)) (a n) := by
  constructor
  · intro x hx
    have := totalCost a ha h0 n
    have h := monoCost (wt a) (mem_powerset.mp hx)
    omega
  · intro i hi
    have h := hf i hi
    rw [massEq a ha h0,mul_sum] at h
    have e : (∑ x ∈ fib (wt a) (range (n+1)) i,
        (2:ℝ)^(n+1) * prob (1/2) (range (n+1)) x) =
        ∑ _x ∈ fib (wt a) (range (n+1)) i, (1:ℝ) := by
      apply sum_congr rfl
      intro x hx
      have le := Finset.card_le_card (mem_powerset.mp (mem_filter.mp hx).1)
      rw [card_range] at le
      unfold prob
      rw [card_range,show (1:ℝ)-1/2 = 1/2 by norm_num,← pow_add,Nat.sub_add_cancel le,← mul_pow]
      norm_num
    rw [e,sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  · rintro (_|j)
    · exact Nat.zero_lt_one
    · exact Nat.sub_pos_of_lt (ha (Nat.lt_succ_self j))

lemma indexSum (D : Finset Diff) (f : Diff → ℝ) :
    (∑ i : Fin D.card, f (D.equivFin.symm i).val) = ∑ d ∈ D, f d := by
  rw [← D.sum_coe_sort f]
  exact Fintype.sum_equiv D.equivFin.symm _ _ (fun _ => rfl)

end
end TwoPath
open TwoPath

theorem OMA.solution : OMA.R_mo_514729_R5.H1 := by
  intro a ha h0 n hf
  let s := range (n+1)
  let D := pairs (wt a) s
  have g : Good (wt a) s (a n) := goodCube a ha h0 n hf
  have hs : s.card = n+1 := card_range _
  obtain ⟨h₁,h₂⟩ := budgets g (by rw [hs]; omega)
  rw [hs] at h₁ h₂
  refine ⟨D.card, fun i => (D.equivFin.symm i).val.1.card,
    fun i => (D.equivFin.symm i).val.2.card,?_,?_,?_,?_⟩
  · intro i
    exact minSize g (D.equivFin.symm i).property
  · exact (indexSum D (fun d => 2 / (2:ℝ)^size d * size d)).trans_lt h₁
  · exact (indexSum D (fun d => 2 / (2:ℝ)^size d * (delta d)^2)).trans_le h₂
  · intro p _
    change entropy a n p = (↑(n+1:ℕ):ℝ) * Real.binEntropy p -
      ∑ i : Fin D.card, term p (D.equivFin.symm i).val
    rw [indexSum]
    have h := allGaps g p
    rw [hs] at h
    change -(∑ i ∈ range (a n), L (mass a p n i)) = _
    simp only [massEq a ha h0]
    change -(∑ i ∈ range (a n), L (∑ x ∈ fib (wt a) s i, prob p s x)) = _
    rw [h]
    unfold D
    ring
