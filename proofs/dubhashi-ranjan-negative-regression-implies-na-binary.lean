import OMAStatements.S_dubhashi_ranjan_negative_regression_implies_na_binary
open OMA.S_dubhashi_ranjan_negative_regression_implies_na_binary
namespace OMA_Helpers
open Finset Filter Topology
abbrev P := ℕ × ℕ
structure Box where
  a : ℕ
  b : ℕ
  m : ℕ
  n : ℕ

def boxes : List Box :=
  (List.range 4).flatMap fun m => (List.range 5).flatMap fun n =>
  (List.range (4-m)).flatMap fun a => (List.range (5-n)).map fun b => ⟨a,b,m,n⟩

def Box.atP (r : Box) (p : P) : P := (r.a+p.1,r.b+p.2)
def Box.next (r : Box) (i : Bool) : Box :=
  if i then {r with a := r.a+1} else {r with b := r.b+1}

def cuts : ℕ → ℕ → List (ℕ → ℕ)
  | 0, n => (List.range (n+1)).map fun k _ => k
  | m+1, n => (List.range (n+1)).flatMap fun k =>
    (cuts m k).map fun f i => Nat.casesOn i k f

def upto (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (f 0) (fun i s => s + f (i+1)) n
def mass (r : Box) (w : P → ℕ) (f : ℕ → ℕ) : ℕ :=
  upto r.m fun i => r.m.choose i * upto r.n fun j =>
    if f i ≤ j then r.n.choose j * w (r.atP (i,j)) else 0
def full (r : Box) (w : P → ℕ) := mass r w (fun _ => 0)

-- The two tables are based on Swee Hong Chan, Conditional negative correlation
-- does not imply conditional negative association, Section 2.
def M (p : P) : ℕ :=
  1000 ^ (57 - ([[24,13,10,8,7],[10,0,1,3,6],[8,1,10,20,31],
    [7,3,20,38,57]] : List (List ℕ))[p.1]!.getD p.2 0)
def N (p : P) : ℕ :=
  let t : ℕ := 1000
  let c := 8*t^7
  M p * ([[c+12*t^17,c+3,c+2,c+1,c-16],[c+3,c,c-18,c-19,c-17*t^6],
    [c+2,c-18,c-4*t^7,c-5*t^7,c-6*t^7],
    [c-16,c-17*t^3,c-5*t^7,c-6*t^7,c-7*t^7]] : List (List ℕ))[p.1]!.getD p.2 0

def root : Box := ⟨0,0,3,4⟩
def ev (i : ℕ) : ℕ := if i = 0 then 5 else 1
def L (p : P) : ℕ :=
  N p * mass root M ev + if p = (0,0) then
    mass root N ev * full root M - mass root M ev * full root N else 0

def proper (r : Box) (f : ℕ → ℕ) : Bool := 0 < f 0 && f r.m ≤ r.n
def test (r : Box) : Bool :=
  let x := full r M
  let y := full r L
  let z := full r N
  (cuts r.m (r.n+1)).all (fun f => !proper r f ||
    (let u := mass r M f
     let v := mass r L f
     let w := mass r N f
     decide (v*x < u*y ∨ v*x = u*y ∧ u*z < w*x))) &&
  [true,false].all fun i =>
    let s := r.next i
    !(decide (s.a+s.m ≤ 3 ∧ s.b+s.n ≤ 4)) ||
    (let d := full s M
     decide (full s L*x < y*d ∧ full s N*x < z*d) &&
     (cuts r.m (r.n+1)).all fun f => !proper r f ||
       decide (mass s M f*x < mass r M f*d))

theorem verified : boxes.all test = true := by decide +kernel

theorem special : mass root L ev * full root M = mass root M ev * full root L ∧
    mass root M ev * full root N < mass root N ev * full root M := by decide +kernel

def Box.valid (r : Box) := r.a + r.m ≤ 3 ∧ r.b + r.n ≤ 4
def Box.grid (r : Box) := range (r.m+1) ×ˢ range (r.n+1)
def Box.mult (r : Box) (p : P) : ℝ := (r.m.choose p.1 : ℝ) * r.n.choose p.2
abbrev V := (P → ℕ) → ℝ
def pt (p : P) : V := fun w => w p
def tot (r : Box) : V := fun w => full r w
def part (r : Box) (f : ℕ → ℕ) : V := fun w => mass r w f
def K (t : ℝ) (x y : V) := x M*y M - t*(x L*y L) + t^2*(x N*y N)

lemma checked {r : Box} (hr : r.valid) : test r = true := by
  apply List.all_eq_true.mp verified
  simp only [boxes, List.mem_flatMap, List.mem_map, List.mem_range]
  unfold Box.valid at hr
  exact ⟨r.m, by omega, r.n, by omega, r.a, by omega, r.b, by omega, rfl⟩

lemma slope {r : Box} (hr : r.valid) (i : Bool) (hs : (r.next i).valid) :
    let s := r.next i
    tot s L * tot r M < tot r L * tot s M ∧
    tot s N * tot r M < tot r N * tot s M ∧
    ∀ f ∈ cuts r.m (r.n+1), proper r f = true →
      part s f M * tot r M < part r f M * tot s M := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked hr)).2 i (by cases i <;> simp)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h.resolve_left (not_not.mpr hs)
  refine ⟨by unfold tot; exact_mod_cast a, by unfold tot; exact_mod_cast b, ?_⟩
  intro f hf hp
  unfold part tot
  exact_mod_cast (c f hf).resolve_left (by simp [hp])

lemma sign {r : Box} (hr : r.valid) {f : ℕ → ℕ} (hf : f ∈ cuts r.m (r.n+1))
    (hp : proper r f = true) :
    part r f L * tot r M < part r f M * tot r L ∨
    part r f L * tot r M = part r f M * tot r L ∧
    part r f M * tot r N < part r f N * tot r M := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked hr)).1 f hf
  simp only [hp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  unfold part tot
  exact_mod_cast h

lemma upto_eq (n : ℕ) (f : ℕ → ℕ) : upto n f = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [upto]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

lemma grid_sum (r : Box) (f : ℕ → ℕ) (w : P → ℕ) :
    ∑ p ∈ r.grid, (if f p.1 ≤ p.2 then r.mult p * pt (r.atP p) w else 0) = part r f w := by
  simp only [Box.grid, sum_product, Box.mult, pt, part, mass, upto_eq]
  push_cast
  simp only [mul_sum, mul_ite, mul_zero, mul_assoc]

lemma grid_full (r : Box) (w : P → ℕ) :
    ∑ p ∈ r.grid, r.mult p * pt (r.atP p) w = tot r w := by
  simpa [part, tot, full] using grid_sum r (fun _ => 0) w

lemma getcut (m n : ℕ) (f : ℕ → ℕ) (h : Antitone f) (hn : f 0 ≤ n) :
    ∃ g ∈ cuts m n, ∀ i ≤ m, g i = f i := by
  induction m generalizing n f with
  | zero =>
    exact ⟨fun _ => f 0, List.mem_map.mpr ⟨f 0, List.mem_range.mpr (by omega), rfl⟩,
      by intro i hi; simp [show i = 0 by omega]⟩
  | succ m ih =>
    obtain ⟨g,hg,e⟩ := ih (f 0) (fun i => f (i+1)) (fun _ _ h' => h (by omega))
      (h (Nat.zero_le 1))
    refine ⟨_, List.mem_flatMap.mpr ⟨f 0,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨g,hg,rfl⟩⟩, ?_⟩
    rintro (_|i) hi
    · rfl
    · exact e i (by omega)

def Good (r : Box) (D : P → ℝ) :=
  ∀ f ∈ cuts r.m (r.n+1), proper r f = true →
    0 ≤ ∑ p ∈ r.grid, if f p.1 ≤ p.2 then D p else 0

lemma layer {r : Box} {D : P → ℝ} (hd : Good r D) (g : P → ℝ)
    (hg : Monotone g) (hz : g (0,0) = 0) : 0 ≤ ∑ p ∈ r.grid, D p * g p := by
  classical
  by_cases h : (r.grid.filter (fun p => 0 < g p)).Nonempty
  · obtain ⟨p,hp,hmin⟩ := exists_min_image _ g h
    obtain ⟨hp',hpos⟩ := mem_filter.mp hp
    let f (i : ℕ) := ((range (r.n+1)).filter fun j => g (i,j) < g p).card
    have hf : Antitone f := by
      intro i k hik
      apply card_le_card
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨a, lt_of_le_of_lt (hg (show (i,j) ≤ (k,j) from ⟨hik,le_rfl⟩)) b⟩
    have he (i j : ℕ) (hj : j ≤ r.n) : f i ≤ j ↔ g p ≤ g (i,j) := by
      constructor
      · intro H
        by_contra! h'
        have hh : range (j+1) ⊆ (range (r.n+1)).filter fun k => g (i,k) < g p := by
          intro k hk
          have hkj := Nat.le_of_lt_succ (mem_range.mp hk)
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),
            lt_of_le_of_lt (hg (show (i,k) ≤ (i,j) from ⟨le_rfl,hkj⟩)) h'⟩
        have := card_le_card hh
        rw [card_range] at this
        exact (Nat.not_succ_le_self j) (this.trans H)
      · intro H
        apply le_trans _ (card_range j).le
        apply card_le_card
        intro k hk
        exact mem_range.mpr (lt_of_not_ge fun h' =>
          (mem_filter.mp hk).2.not_ge (H.trans (hg (show (i,j) ≤ (i,k) from ⟨le_rfl,h'⟩))))
    obtain ⟨u,hu,eu⟩ := getcut r.m (r.n+1) f hf
      ((card_filter_le _ _).trans (card_range _).le)
    have htop : p ≤ (r.m,r.n) := by simpa [Box.grid, Prod.le_def] using hp'
    have hcut := hd u hu (by
      simp only [proper, Bool.and_eq_true, decide_eq_true_eq, eu 0 (Nat.zero_le _), eu r.m le_rfl]
      exact ⟨lt_of_not_ge (fun h' => hpos.not_ge ((he 0 0 (Nat.zero_le _)).mp h' |>.trans hz.le)),
        (he _ _ le_rfl).mpr (hg htop)⟩)
    let w (q : P) := max (g q - g p) 0
    have hw := layer hd w (fun _ _ h' => max_le_max (sub_le_sub (hg h') le_rfl) le_rfl)
      (by simp [w,hz,hpos.le])
    apply le_of_le_of_eq (add_nonneg hw (mul_nonneg hcut hpos.le))
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have ht : q ≤ (r.m,r.n) := by simpa [Box.grid, Prod.le_def] using hq
    have hq0 : 0 ≤ g q := hz ▸ hg (show (0,0) ≤ q from ⟨Nat.zero_le _,Nat.zero_le _⟩)
    simp only [eu q.1 ht.1, he _ _ ht.2]
    by_cases h' : g p ≤ g q
    · simp [w,h']; ring
    · have eq : g q = 0 := le_antisymm (le_of_not_gt fun hq' => h' (hmin q (mem_filter.mpr ⟨hq,hq'⟩))) hq0
      rw [if_neg h']
      simp [w,eq,hpos.le]
  · apply le_of_eq
    symm
    apply sum_eq_zero
    intro q hq
    have hq0 : 0 ≤ g q := hz ▸ hg (show (0,0) ≤ q from ⟨Nat.zero_le _,Nat.zero_le _⟩)
    rw [le_antisymm (le_of_not_gt fun hq' => h ⟨q,mem_filter.mpr ⟨hq,hq'⟩⟩) hq0, mul_zero]
termination_by (r.grid.filter fun p => 0 < g p).card
decreasing_by
  apply card_lt_card
  constructor
  · intro q hq
    obtain ⟨a,b⟩ := mem_filter.mp hq
    simp at b
    exact mem_filter.mpr ⟨a,hpos.trans b⟩
  · intro hs
    have := (mem_filter.mp (hs hp)).2
    simp at this

lemma soon {F : ℝ → ℝ} (hc : Continuous F) (hp : 0 < F 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < F t :=
  (hc.continuousAt.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds

lemma finiteSoon {α : Type} (s : Finset α) (F : ℝ → α → Prop)
    (h : ∀ i ∈ s, ∀ᶠ t in 𝓝[>] (0:ℝ), F t i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ s, F t i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    filter_upwards [h a (by simp), ih (fun i hi => h i (by simp [hi]))] with t ha hs
    simpa using And.intro ha hs

lemma posM (p : P) : 0 < pt p M := by unfold pt M; positivity

lemma posT (r : Box) : 0 < tot r M := by
  rw [← grid_full]
  apply sum_pos'
  · intro i _
    unfold Box.mult
    exact mul_nonneg (by positivity) (posM _).le
  · exact ⟨(0,0), by simp [Box.grid], by simpa [Box.mult] using posM (r.atP (0,0))⟩

lemma det (a b c d : V) (hl : b L*a M < a L*b M) (hn : b N*a M < a N*b M)
    (hd : d L*c M < d M*c L ∨ d L*c M = d M*c L ∧ d M*c N < d N*c M) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < K t a d*K t b c - K t b d*K t a c := by
  let x := (a L*b M-b L*a M)*(d M*c L-d L*c M)
  let y := (a N*b M-b N*a M)*(d N*c M-d M*c N)
  let z := (a N*b L-b N*a L)*(d L*c N-d N*c L)
  have he (t : ℝ) : K t a d*K t b c - K t b d*K t a c = t*(x+t*(y+t*z)) := by
    unfold K x y z
    ring
  simp_rw [he]
  rcases hd with h|⟨h,h'⟩
  · have hx : 0 < x := mul_pos (sub_pos.mpr hl) (sub_pos.mpr h)
    filter_upwards [self_mem_nhdsWithin, soon (F := fun t => x+t*(y+t*z))
      (by fun_prop) (by simpa using hx)] with t ht ht'
    exact mul_pos ht ht'
  · have hx : x = 0 := by simp [x,h]
    have hy : 0 < y := mul_pos (sub_pos.mpr hn) (sub_pos.mpr h')
    filter_upwards [self_mem_nhdsWithin, soon (F := fun t => y+t*z)
      (by fun_prop) (by simpa using hy)] with t ht ht'
    rw [hx,zero_add]
    exact mul_pos ht (mul_pos ht ht')

lemma symK (t : ℝ) (x y : V) : K t x y = K t y x := by unfold K; ring

lemma linearK {α : Type} (s : Finset α) (w : α → ℝ) (v : α → V) (u : V)
    (h : ∀ a, ∑ i ∈ s, w i * v i a = u a) (t : ℝ) (b : V) :
    ∑ i ∈ s, w i * K t (v i) b = K t u b := by
  unfold K
  rw [← h M, ← h L, ← h N]
  simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def C (r : Box) (p : P) := pt (r.atP p)
def diff (t : ℝ) (r s u : Box) (a b c : V) :=
  K t a c * K t (tot s) (tot u) - K t b c * K t (tot r) (tot u)

lemma cutK (r : Box) (f : ℕ → ℕ) (t : ℝ) (b : V) :
    ∑ p ∈ r.grid, (if f p.1 ≤ p.2 then r.mult p * K t (C r p) b else 0) =
    K t (part r f) b := by
  simpa only [ite_mul,zero_mul] using linearK r.grid
    (fun p => if f p.1 ≤ p.2 then r.mult p else 0) (C r) (part r f)
    (fun a => by simpa only [ite_mul,zero_mul,C] using grid_sum r f a) t b

lemma goodSoon (r : Box) (D : ℝ → P → ℝ)
    (h : ∀ f ∈ cuts r.m (r.n+1), proper r f = true →
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < ∑ p ∈ r.grid, if f p.1 ≤ p.2 then D t p else 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Good r (D t) := by
  classical
  let s := (cuts r.m (r.n+1)).toFinset.filter (fun f => proper r f = true)
  have H := finiteSoon s (fun t f => 0 < ∑ p ∈ r.grid, if f p.1 ≤ p.2 then D t p else 0)
    (fun f hf => h f (List.mem_toFinset.mp (mem_filter.mp hf).1) (mem_filter.mp hf).2)
  filter_upwards [H] with t ht f hf hp
  exact (ht f (by simp [s,hf,hp])).le

lemma goodA {r : Box} (hr : r.valid) (i : Bool) (hs : (r.next i).valid)
    (u : Box) (v : P) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Good r fun p =>
      r.mult p * diff t r (r.next i) u (C r p) (C (r.next i) p) (C u v) := by
  apply goodSoon
  intro f hf hp
  let s := r.next i
  have H := (slope hr i hs).2.2 f hf hp
  have e : s.grid = r.grid ∧ s.mult = r.mult := by cases i <;> exact ⟨rfl,rfl⟩
  have HH := soon (F := fun t => diff t r s u (part r f) (part s f) (C u v))
    (by unfold diff K; fun_prop) (by
      have hh := mul_pos (sub_pos.mpr H) (mul_pos (posM (u.atP v)) (posT u))
      simp only [diff,K,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        sub_zero,add_zero,C]
      change 0 < (part r f M * pt (u.atP v) M) * (tot s M * tot u M) -
        (part s f M * pt (u.atP v) M) * (tot r M * tot u M)
      change 0 < (part r f M * tot s M - part s f M * tot r M) * _ at hh
      linarith only [hh])
  filter_upwards [HH] with t ht
  have eq := cutK s f t (C u v)
  rw [e.1,e.2] at eq
  unfold diff at *
  rw [← cutK r f, ← eq, sum_mul, sum_mul, ← sum_sub_distrib] at ht
  exact ht.trans_eq (sum_congr rfl fun p _ => by split <;> ring)

lemma goodB {r : Box} (hr : r.valid) (i : Bool) (hs : (r.next i).valid)
    {u : Box} (hu : u.valid) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Good u fun p =>
      u.mult p * diff t r (r.next i) u (tot r) (tot (r.next i)) (C u p) := by
  apply goodSoon
  intro f hf hp
  obtain ⟨a,b,_⟩ := slope hr i hs
  filter_upwards [det _ _ _ _ a b (sign hu hf hp)] with t ht
  rw [symK t _ (part u f), symK t _ (part u f), ← cutK, ← cutK, sum_mul, sum_mul,
    ← sum_sub_distrib] at ht
  unfold diff
  refine ht.trans_eq (sum_congr rfl fun p _ => ?_)
  rw [symK t (C u p), symK t (C u p)]
  split <;> ring

abbrev I := Fin 14
abbrev S := Finset I
abbrev B := S × S
def size (x : B) : P := (x.1.card,x.2.card)
def cube (x : B) := x.1.powerset ×ˢ x.2.powerset
def fiber (x : B) (p : P) := powersetCard p.1 x.1 ×ˢ powersetCard p.2 x.2
noncomputable def avg (s : Finset B) (f : B → ℝ) := (∑ x ∈ s, f x) / s.card

lemma upper_count (s x : S) (hx : x ⊆ s) (j : ℕ) (hj : x.card ≤ j) :
    ((powersetCard j s).filter fun y => x ⊆ y).card =
      (s.card-x.card).choose (j-x.card) := by
  rw [← card_sdiff_of_subset hx, ← card_powersetCard]
  refine card_bij' (fun y _ => y \ x) (fun z _ => z ∪ x) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hy
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _),
      by rw [card_sdiff_of_subset hxy,hc]⟩
  · intro z hz
    obtain ⟨hz,hc⟩ := mem_powersetCard.mp hz
    have d := disjoint_of_subset_left hz sdiff_disjoint
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hz.trans sdiff_subset) hx,
      by rw [card_union_of_disjoint d,hc,Nat.sub_add_cancel hj]⟩,subset_union_right⟩
  · exact fun _ hy => sdiff_union_of_subset (mem_filter.mp hy).2
  · intro z hz
    have d := disjoint_of_subset_left (mem_powersetCard.mp hz).1 sdiff_disjoint
    apply Finset.ext
    intro a
    change a ∈ (z ∪ x) \ x ↔ a ∈ z
    exact ⟨fun h => (mem_union.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2,
      fun h => mem_sdiff.mpr ⟨mem_union_left _ h,disjoint_left.mp d h⟩⟩

lemma filtprod (s t : Finset S) (p q : S → Prop) [DecidablePred p] [DecidablePred q] :
    ((s ×ˢ t).filter fun x => p x.1 ∧ q x.2) = s.filter p ×ˢ t.filter q := by
  ext
  simp
  tauto

lemma avg_le (u : B) (p q : P) (h : p ≤ q) (hq : q ≤ size u)
    (f : B → ℝ) (hf : Monotone f) :
    avg (fiber u p) f ≤ avg (fiber u q) f := by
  let a := (u.1.card-p.1).choose (q.1-p.1) * (u.2.card-p.2).choose (q.2-p.2)
  let b := q.1.choose p.1 * q.2.choose p.2
  have ha : 0 < (a : ℝ) := by
    have h1 : q.1 ≤ u.1.card := hq.1
    have h2 : q.2 ≤ u.2.card := hq.2
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (Nat.sub_le_sub_right h1 p.1))
      (Nat.choose_pos (Nat.sub_le_sub_right h2 p.2))
  have hb : 0 < (b : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.choose_pos h.1) (Nat.choose_pos h.2)
  have hc : 0 < ((fiber u q).card : ℝ) := by
    simp only [fiber,card_product,card_powersetCard]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hq.1) (Nat.choose_pos hq.2)
  have up (x : B) (hx : x ∈ fiber u p) :
      ((fiber u q).filter fun y => x ≤ y).card = a := by
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    obtain ⟨e1,e2⟩ := mem_powersetCard.mp h1
    obtain ⟨e3,e4⟩ := mem_powersetCard.mp h2
    simp only [fiber,Prod.le_def,filtprod,card_product,
      upper_count _ _ e1 _ (e2.trans_le h.1),upper_count _ _ e3 _ (e4.trans_le h.2),e2,e4,a]
  have low (x : B) (hx : x ∈ fiber u q) :
      ((fiber u p).filter fun y => y ≤ x).card = b := by
    have sub (s t : S) (hs : t ⊆ s) (n : ℕ) :
        ((powersetCard n s).filter fun z => z ⊆ t) = powersetCard n t := by
      ext z
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    obtain ⟨e1,e2⟩ := mem_powersetCard.mp h1
    obtain ⟨e3,e4⟩ := mem_powersetCard.mp h2
    simp only [fiber,Prod.le_def,filtprod _ _ (fun z => z ⊆ x.1) (fun z => z ⊆ x.2),card_product,sub _ _ e1,sub _ _ e3,
      card_powersetCard,e2,e4,b]
  have dbl (g : B → ℝ) :
      (a : ℝ) * (∑ x ∈ fiber u p, g x) =
        ∑ y ∈ fiber u q, ∑ x ∈ fiber u p with x ≤ y, g x := by
    simp only [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,up x hx]
  have eq := dbl (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at eq
  rw [sum_congr rfl (fun x hx => congrArg (Nat.cast : ℕ → ℝ) (low x hx)), sum_const,
    nsmul_eq_mul] at eq
  have H : (a : ℝ) * (∑ x ∈ fiber u p, f x) ≤ (b : ℝ) * (∑ y ∈ fiber u q, f y) := by
    rw [dbl,mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [← low y hy, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => hf (mem_filter.mp hx).2
  unfold avg
  rw [← mul_div_mul_left _ _ ha.ne',eq,mul_comm _ (b:ℝ)]
  exact (div_le_div_of_nonneg_right H (mul_pos hb hc).le).trans_eq (mul_div_mul_left _ _ hb.ne')

def Fits (r : Box) (u : B) := size u = (r.m,r.n)

lemma sizes {r : Box} {u : B} (h : Fits r u) {x : B} (hx : x ∈ cube u) :
    size x ∈ r.grid := by
  obtain ⟨a,b⟩ := mem_product.mp hx
  have hh : size x ≤ size u := ⟨card_le_card (mem_powerset.mp a),card_le_card (mem_powerset.mp b)⟩
  rw [show size u = _ from h] at hh
  simpa [Box.grid,Prod.le_def] using hh

lemma pool {r : Box} {u : B} (h : Fits r u) (D : P → ℝ) (g : B → ℝ) :
    ∑ x ∈ cube u, D (size x) * g x =
    ∑ p ∈ r.grid, r.mult p * D p * avg (fiber u p) g := by
  rw [← sum_fiberwise_of_maps_to (g := size) (t := r.grid) (fun _ hx => sizes h hx) (fun x => D (size x) * g x)]
  refine sum_congr rfl fun p hp => ?_
  have eq : ((cube u).filter fun x => size x = p) = fiber u p := by
    ext x
    simp [cube,size,fiber,Prod.ext_iff,and_assoc,and_left_comm,and_comm]
  have hm : r.mult p = ((fiber u p).card : ℝ) := by
    obtain ⟨a,b⟩ := Prod.mk.inj h
    simp [Box.mult,fiber,a,b]
  have ht : p ≤ (r.m,r.n) := by simpa [Box.grid,Prod.le_def] using hp
  have hm' : 0 < r.mult p := mul_pos (by exact_mod_cast Nat.choose_pos ht.1)
    (by exact_mod_cast Nat.choose_pos ht.2)
  rw [hm] at hm'
  trans ∑ x ∈ (cube u).filter (fun x => size x = p), D p * g x
  · exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [eq,← mul_sum,hm,avg]
  field_simp

lemma constPool {r : Box} {u : B} (h : Fits r u) (D : P → ℝ) :
    ∑ x ∈ cube u, D (size x) = ∑ p ∈ r.grid, r.mult p * D p := by
  have H := pool h D (fun _ => 1)
  simp only [mul_one] at H
  rw [H]
  refine sum_congr rfl fun p hp => ?_
  have ht : p ≤ size u := by rw [show size u = _ from h]; simpa [Box.grid,Prod.le_def] using hp
  have e : 0 < ((fiber u p).card : ℝ) := by
    rw [fiber,card_product,card_powersetCard,card_powersetCard]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos ht.1) (Nat.choose_pos ht.2)
  simp [avg, e.ne']

lemma liftGood {r : Box} {u : B} (h : Fits r u) (D : P → ℝ)
    (hd : Good r fun p => r.mult p * D p) (g : B → ℝ) (hg : Monotone g) (hz : g (∅,∅) = 0) :
    0 ≤ ∑ x ∈ cube u, D (size x) * g x := by
  rw [pool h]
  let w (p : P) := avg (fiber u (p ⊓ size u)) g
  have hw : Monotone w := fun p q hp => avg_le u _ _ (inf_le_inf hp le_rfl) inf_le_right g hg
  have he (p : P) (hp : p ∈ r.grid) : w p = avg (fiber u p) g := by
    have ht : p ≤ size u := by rw [show size u = _ from h]; simpa [Box.grid,Prod.le_def] using hp
    simp [w,inf_eq_left.mpr ht]
  apply (layer hd w hw (by rw [he _ (by simp [Box.grid])]; simp [fiber,avg,hz])).trans_eq
  exact sum_congr rfl fun p hp => by rw [he _ hp]

lemma sumK {r : Box} {u : B} (h : Fits r u) (t : ℝ) (b : V) :
    ∑ x ∈ cube u, K t (C r (size x)) b = K t (tot r) b :=
  (constPool h (fun p => K t (C r p) b)).trans (linearK _ _ (C r) _ (grid_full r) t b)

def joint (t : ℝ) (r u : Box) (x y : B) := K t (C r (size x)) (C u (size y))

lemma total {r u : Box} {X Y : B} (hx : Fits r X) (hy : Fits u Y) (t : ℝ) :
    ∑ y ∈ cube Y, ∑ x ∈ cube X, joint t r u x y = K t (tot r) (tot u) := by
  simp only [joint,sumK hx]
  simp_rw [symK t (tot r)]
  exact sumK hy t _

lemma pair {r u : Box} {X Y : B} (hx : Fits r X) (hy : Fits u Y)
    (hr : r.valid) (hu : u.valid) (i : Bool) (hs : (r.next i).valid) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ F : B → B → ℝ, (∀ y, Monotone fun x => F x y) →
      (∀ x, Monotone (F x)) →
      (∑ y ∈ cube Y, ∑ x ∈ cube X, joint t (r.next i) u x y * F x y) *
        (∑ y ∈ cube Y, ∑ x ∈ cube X, joint t r u x y) ≤
      (∑ y ∈ cube Y, ∑ x ∈ cube X, joint t r u x y * F x y) *
        (∑ y ∈ cube Y, ∑ x ∈ cube X, joint t (r.next i) u x y) := by
  let s := r.next i
  have hx' : Fits s X := by cases i <;> exact hx
  filter_upwards [goodB hr i hs hu,finiteSoon (cube Y) (fun t y =>
    Good r fun p => r.mult p * diff t r s u (C r p) (C s p) (C u (size y)))
    (fun y _ => goodA hr i hs u (size y))] with t hb ha F h1 h2
  let z : B := (∅,∅)
  let d (x y : B) := diff t r s u (C r (size x)) (C s (size x)) (C u (size y))
  let e (p : P) := diff t r s u (tot r) (tot s) (C u p)
  have he (y : B) : ∑ x ∈ cube X, d x y = e (size y) := by
    simp only [d,e,diff,sum_sub_distrib,← sum_mul,sumK hx,sumK hx']
  have he0 : ∑ y ∈ cube Y, e (size y) = 0 := by
    simp only [e,diff,sum_sub_distrib,← sum_mul]
    simp_rw [symK t (tot r),symK t (tot s),sumK hy]
    ring
  have hB := liftGood hy e hb (fun y => F z y - F z z)
    (fun _ _ h => sub_le_sub (h2 z h) le_rfl) (sub_self _)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,he0,zero_mul,sub_zero] at hB
  have H : 0 ≤ ∑ y ∈ cube Y, ∑ x ∈ cube X, d x y * F x y := by
    apply hB.trans
    refine sum_le_sum fun y hy' => ?_
    have hA := liftGood hx _ (ha y hy') (fun x => F x y - F z y)
      (fun _ _ h => sub_le_sub (h1 y h) le_rfl) (sub_self _)
    change 0 ≤ ∑ x ∈ cube X, d x y * (F x y - F z y) at hA
    simpa only [mul_sub,sum_sub_distrib,← sum_mul,he,sub_nonneg] using hA
  rw [total hx hy,total hx' hy]
  simp only [d,diff,sub_mul,sum_sub_distrib,mul_right_comm _ (K t (tot s) (tot u)),
    mul_right_comm _ (K t (tot r) (tot u)),← sum_mul,sub_nonneg] at H
  exact H

abbrev Ω := I → Bool
def side (j : I) := decide (j.val ≥ 7)
def kind (j : I) := decide (j.val % 7 < 3)
def sel (b i : Bool) (D : S) := D.filter fun j => side j = b ∧ kind j = i
def block (b : Bool) (D : S) : B := (sel b true D, sel b false D)
def ones (x : Ω) : S := univ.filter fun j => x j = true
def make (D : S) (x y : B) : Ω := fun j => decide (j ∈ D ∪ x.1 ∪ x.2 ∪ y.1 ∪ y.2)
def rect (b : Bool) (J D : S) : Box :=
  ⟨(sel b true D).card,(sel b false D).card,(sel b true Jᶜ).card,(sel b false Jᶜ).card⟩
def free (b : Bool) (J : S) := block b Jᶜ
def space (J D : S) := univ.filter fun x : Ω => ones x ∩ J = D
def weight (t : ℝ) (x : Ω) := K t (pt (size (block false (ones x)))) (pt (size (block true (ones x))))

lemma counts (b : Bool) : size (block b univ) = (3,4) := by cases b <;> decide +kernel

lemma validRect (b : Bool) {J D : S} (hd : D ⊆ J) : (rect b J D).valid := by
  have H (i : Bool) : (sel b i D).card + (sel b i Jᶜ).card ≤ (sel b i univ).card := by
    have d : Disjoint (sel b i D) (sel b i Jᶜ) := by
      simp only [disjoint_left,sel,mem_filter,mem_compl]
      grind
    rw [← card_union_of_disjoint d]
    apply card_le_card
    intro j
    simp [sel]
    grind
  have a := H true
  have c := H false
  obtain ⟨e,f⟩ := Prod.mk.inj (counts b)
  exact ⟨a.trans e.le,c.trans f.le⟩

lemma fitRect (b : Bool) (J D : S) : Fits (rect b J D) (free b J) := rfl

lemma hit {b : Bool} {J : S} {x : B} (h : x ∈ cube (free b J)) :
    (∀ j ∈ x.1, j ∉ J ∧ side j = b ∧ kind j = true) ∧
    (∀ j ∈ x.2, j ∉ J ∧ side j = b ∧ kind j = false) := by
  simpa only [cube,free,block,mem_product,mem_powerset,subset_iff,sel,mem_filter,mem_compl] using h

lemma recover {b : Bool} {J D : S} (hd : D ⊆ J) {x y : B}
    (hx : x ∈ cube (free b J)) (hy : y ∈ cube (free (!b) J)) :
    make D x y ∈ space J D ∧
    block b (ones (make D x y) \ J) = x ∧ block (!b) (ones (make D x y) \ J) = y ∧
    block b (ones (make D x y)) = (sel b true D ∪ x.1,sel b false D ∪ x.2) ∧
    block (!b) (ones (make D x y)) = (sel (!b) true D ∪ y.1,sel (!b) false D ∪ y.2) := by
  have H := hit hx
  have G := hit hy
  simp only [space,mem_filter,mem_univ,true_and,block,Prod.ext_iff,Finset.ext_iff,
    sel,ones,make,mem_inter,mem_union,decide_eq_true_eq]
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro j <;> cases b <;> grind

lemma enumerate (b : Bool) {J D : S} (hd : D ⊆ J) (F : Ω → ℝ) :
    ∑ x ∈ space J D, F x =
    ∑ y ∈ cube (free (!b) J), ∑ x ∈ cube (free b J), F (make D x y) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => make D p.2 p.1)
    (fun z _ => (block (!b) (ones z \ J),block b (ones z \ J))) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact (recover hd (mem_product.mp hp).2 (mem_product.mp hp).1).1
  · intro z hz
    simp only [cube,free,block,mem_product,mem_powerset,subset_iff,sel,mem_filter,mem_compl]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro j hj <;> exact ⟨(mem_sdiff.mp hj.1).2,hj.2⟩
  · intro p hp
    have H := recover hd (mem_product.mp hp).2 (mem_product.mp hp).1
    exact Prod.ext H.2.2.1 H.2.1
  · intro z hz
    have he := (mem_filter.mp hz).2
    funext j
    have hj := Finset.ext_iff.mp he j
    apply Bool.eq_iff_iff.mpr
    simp only [make,block,sel,ones,mem_filter,mem_univ,true_and,mem_union,
      mem_inter,decide_eq_true_eq] at hj ⊢
    grind

lemma evalW {b : Bool} {J D : S} (hd : D ⊆ J) {x y : B}
    (hx : x ∈ cube (free b J)) (hy : y ∈ cube (free (!b) J)) (t : ℝ) :
    weight t (make D x y) = joint t (rect b J D) (rect (!b) J D) x y := by
  have key (c : Bool) (z : B) (hz : z ∈ cube (free c J))
      (h : block c (ones (make D x y)) = (sel c true D ∪ z.1,sel c false D ∪ z.2)) :
      size (block c (ones (make D x y))) = (rect c J D).atP (size z) := by
    have H := hit hz
    have h1 : Disjoint (sel c true D) z.1 := by simp only [disjoint_left,sel,mem_filter]; grind
    have h2 : Disjoint (sel c false D) z.2 := by simp only [disjoint_left,sel,mem_filter]; grind
    rw [h,size,card_union_of_disjoint h1,card_union_of_disjoint h2]
    rfl
  obtain ⟨h1,h2⟩ := (recover hd hx hy).2.2.2
  have a := key b x hx h1
  have c := key (!b) y hy h2
  unfold weight joint C
  cases b <;> simp only [Bool.not_false,Bool.not_true] at c ⊢
  · rw [a,c]
  · rw [a,c]; exact symK _ _ _

lemma rep (b : Bool) {J D : S} (hd : D ⊆ J) (t : ℝ) (F : Ω → ℝ)
    (hf : ∀ x y : Ω, (∀ j ∉ J, x j = y j) → F x = F y) :
    ∑ z ∈ space J D, weight t z * F z =
    ∑ y ∈ cube (free (!b) J), ∑ x ∈ cube (free b J),
      joint t (rect b J D) (rect (!b) J D) x y * F (make ∅ x y) := by
  rw [enumerate b hd]
  refine sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_
  rw [evalW hd hx hy]
  congr 1
  apply hf
  intro j hj
  simp [make,show j ∉ D from fun h => hj (hd h)]

lemma rep0 (b : Bool) {J D : S} (hd : D ⊆ J) (t : ℝ) :
    ∑ z ∈ space J D, weight t z =
    ∑ y ∈ cube (free (!b) J), ∑ x ∈ cube (free b J),
      joint t (rect b J D) (rect (!b) J D) x y := by
  simpa only [mul_one] using rep b hd t (fun _ => 1) (fun _ _ _ => rfl)

lemma changeRect {j : I} (J D : S) (hj : j ∉ D) :
    rect (side j) J (insert j D) = (rect (side j) J D).next (kind j) ∧
    rect (!side j) J (insert j D) = rect (!side j) J D := by
  have h (b i : Bool) : sel b i (insert j D) =
      if side j = b ∧ kind j = i then insert j (sel b i D) else sel b i D :=
    filter_insert ..
  have h' (b i : Bool) : j ∉ sel b i D := by simp [sel,hj]
  cases e : kind j <;> simp [rect,h,e,Box.next,h']

noncomputable def ratio (t : ℝ) (J D : S) (F : Ω → ℝ) :=
  (∑ z ∈ space J D, weight t z * F z) / ∑ z ∈ space J D, weight t z

lemma posW : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, 0 < weight t x := by
  apply eventually_all.mpr
  intro x
  apply soon (by unfold weight K; fun_prop)
  simp only [weight,K,zero_mul,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,add_zero]
  exact mul_pos (posM _) (posM _)

lemma posSpace {t : ℝ} (ht : ∀ x, 0 < weight t x) {J D : S} (hd : D ⊆ J) :
    0 < ∑ x ∈ space J D, weight t x := by
  apply sum_pos (fun x _ => ht x)
  refine ⟨fun j => decide (j ∈ D),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  ext j
  simp [ones]
  exact fun h => hd h

def Step (t : ℝ) (J D : S) (j : I) := D ⊆ J → j ∈ J → j ∉ D →
  ∀ F : Ω → ℝ, Monotone F → (∀ x y : Ω, (∀ i ∉ J, x i = y i) → F x = F y) →
    ratio t J (insert j D) F ≤ ratio t J D F

lemma steps : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ J D j, Step t J D j := by
  apply eventually_all.mpr
  intro J
  apply eventually_all.mpr
  intro D
  apply eventually_all.mpr
  intro j
  by_cases H : D ⊆ J ∧ j ∈ J ∧ j ∉ D
  case neg => exact Eventually.of_forall fun _ h h' h'' => (H ⟨h,h',h''⟩).elim
  obtain ⟨hd,hj,h'⟩ := H
  have he := insert_subset hj hd
  obtain ⟨a,b⟩ := changeRect J D h'
  have ha := validRect (side j) he
  rw [a] at ha
  filter_upwards [posW,pair (fitRect (side j) J D) (fitRect (!side j) J D)
    (validRect _ hd) (validRect _ hd) (kind j) ha] with t ht hp _ _ _ F hF hf
  unfold ratio
  rw [div_le_div_iff₀ (posSpace ht he) (posSpace ht hd),rep (side j) he t F hf,
    rep (side j) hd t F hf,rep0 (side j) he,rep0 (side j) hd,a,b]
  apply hp (fun x y => F (make ∅ x y))
  · intro y x x' h
    apply hF
    intro k
    simp [make,Bool.le_iff_imp]
    have h1 : x.1 ⊆ x'.1 := h.1
    have h2 : x.2 ⊆ x'.2 := h.2
    grind
  · intro x y y' h
    apply hF
    intro k
    simp [make,Bool.le_iff_imp]
    have h1 : y.1 ⊆ y'.1 := h.1
    have h2 : y.2 ⊆ y'.2 := h.2
    grind

def bits (J : S) (a : J → Bool) : S := J.filter fun j => ∃ h : j ∈ J, a ⟨j,h⟩ = true

lemma bits_eq (J : S) (a : J → Bool) :
    (univ.filter fun x : Ω => J.restrict x = a) = space J (bits J a) := by
  ext x
  simp only [space,mem_filter,mem_univ,true_and,Finset.ext_iff,ones,mem_inter,bits]
  constructor
  · intro h j
    subst a
    simp [Finset.restrict]
    tauto
  · intro h
    funext j
    apply Bool.eq_iff_iff.mpr
    simpa [j.property,Finset.restrict] using h j.val

noncomputable def Z (t : ℝ) := ∑ x, weight t x
noncomputable def law (t : ℝ) (x : Ω) := weight t x / Z t

lemma reg {t : ℝ} (ht : ∀ J D j, Step t J D j) (hz : 0 < Z t) :
    NegativeRegression (law t) := by
  intro A J hAJ f hf a b hab _ _
  let F (x : Ω) := f (A.restrict x)
  have hF : Monotone F := fun _ _ h => hf fun i => h i.val
  have he : ∀ x y : Ω, (∀ j ∉ J, x j = y j) → F x = F y := by
    intro x y h
    exact congrArg f (funext fun j => h j.val (disjoint_left.mp hAJ j.property))
  have eq (c : J → Bool) : condExpect (law t) F J c = ratio t J (bits J c) F := by
    simp only [condExpect,probEq,bits_eq,law,div_mul_eq_mul_div,← sum_div,ratio]
    exact div_div_div_cancel_right₀ hz.ne' _ _
  change condExpect _ F _ _ ≤ condExpect _ F _ _
  rw [eq,eq]
  have sub : bits J a ⊆ bits J b := by
    intro j hj
    obtain ⟨h,h',e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h,h',Bool.le_iff_imp.mp (hab ⟨j,h'⟩) e⟩
  have H (U : S) (hu : U ⊆ J) : ratio t J (U ∪ bits J a) F ≤ ratio t J (bits J a) F := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert j U _ ih =>
      obtain ⟨hj,hU⟩ := insert_subset_iff.mp hu
      rw [insert_union]
      by_cases h : j ∈ U ∪ bits J a
      · rw [insert_eq_of_mem h]; exact ih hU
      · exact (ht J _ j (union_subset hU (filter_subset _ _)) hj h F hF he).trans (ih hU)
  simpa only [union_eq_left.mpr sub] using H (bits J b) (filter_subset _ _)

def flag (i : Bool) (p : P) : ℝ :=
  if i = true ∧ 0 < p.1 ∧ 0 < p.2 then 1 else if i then 0 else 1
def event (b i : Bool) (x : Ω) := flag i (size (block b (ones x)))
def val (i : Bool) : V := if i then part root ev else tot root

lemma monoEv (b : Bool) : Monotone (event b true) := by
  intro x y h
  have H (i : Bool) : (sel b i (ones x)).card ≤ (sel b i (ones y)).card := by
    apply card_le_card
    intro j hj
    simp [sel,ones] at hj ⊢
    exact ⟨Bool.le_iff_imp.mp (h j) hj.1,hj.2⟩
  have a := H true
  have c := H false
  simp only [event,flag,size,block,true_and, if_true]
  split_ifs <;> grind

lemma dep (b : Bool) (x y : Ω) (h : ∀ j, side j = b → x j = y j) :
    event b true x = event b true y := by
  have H (i : Bool) : sel b i (ones x) = sel b i (ones y) := by
    ext j
    simp [sel,ones]
    grind
  unfold event block
  rw [H,H]

lemma flag_sum (b i : Bool) (w : P → ℕ) :
    ∑ x ∈ cube (free b ∅), flag i (size x) * C root (size x) w = val i w := by
  have hh : Fits root (free b ∅) := by simpa [Fits,free,root] using counts b
  rw [constPool hh (fun p => flag i p * C root p w)]
  cases i
  · simpa [val,flag,C] using grid_full root w
  · refine Eq.trans ?_ (grid_sum root ev w)
    refine sum_congr rfl fun p hp => ?_
    have ht : p ≤ (root.m,root.n) := by simpa [Box.grid,Prod.le_def] using hp
    have H : p.2 ≤ 4 := ht.2
    simp [flag,C,ev]
    split_ifs <;> grind

lemma moment (t : ℝ) (i j : Bool) :
    ∑ z, weight t z * (event false i z * event true j z) = K t (val i) (val j) := by
  have e : space ∅ ∅ = univ := by simp [space]
  have er (b : Bool) : rect b ∅ ∅ = root := by
    have c := counts b
    simp [size,block] at c
    simp [rect,root,sel] at *
    exact c
  rw [← e, enumerate false (Subset.refl ∅)]
  rw [symK, ← linearK _ _ _ _ (flag_sum true j) t (val i)]
  refine sum_congr rfl fun y hy => ?_
  rw [symK, ← linearK _ _ _ _ (flag_sum false i) t (C root (size y)),mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have h := recover (Subset.refl ∅) hx hy
  have h1 := h.2.1
  have h2 := h.2.2.1
  simp only [sdiff_empty,Bool.not_false] at h1 h2
  rw [evalW (Subset.refl ∅) hx hy,er,er]
  unfold event joint
  rw [h1,h2]
  ring

lemma violate (a b : V) (hl : b L * a M = b M * a L) (hn : b M * a N < b N * a M) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), K t b a * K t a b < K t b b * K t a a := by
  filter_upwards [self_mem_nhdsWithin, soon
    (F := fun t => (b N*a M-b M*a N)^2 - t*(b L*a N-b N*a L)^2)
    (by fun_prop) (by simpa using pow_pos (sub_pos.mpr hn) 2)] with t ht ht'
  apply sub_pos.mp
  apply (mul_pos (pow_pos (show 0 < t from ht) 2) ht').trans_eq
  unfold K
  linear_combination t * (b L*a M-b M*a L) * hl

end OMA_Helpers
open OMA_Helpers
theorem OMA.disproof : ¬ (type_of% @OMA.S_dubhashi_ranjan_negative_regression_implies_na_binary.main) := by
  intro h
  have H := violate (val false) (val true)
    (by change part root ev L * tot root M = part root ev M * tot root L
        unfold part tot
        exact_mod_cast special.1)
    (by change part root ev M * tot root N < part root ev N * tot root M
        unfold part tot
        exact_mod_cast special.2)
  obtain ⟨t,ht,hs,hv⟩ := (posW.and (steps.and H)).exists
  have hz : 0 < Z t := Finset.sum_pos (fun x _ => ht x) Finset.univ_nonempty
  have na := h 14 (law t) (fun x => div_nonneg (ht x).le hz.le)
    (by unfold law; rw [← Finset.sum_div]; exact div_self hz.ne') (reg hs hz)
  have he := na (Finset.univ.filter fun j => side j = false)
    (event false true) (event true true) (monoEv _) (monoEv _)
    (fun x y H => dep _ _ _ fun j hj => H j (by simp [hj]))
    (fun x y H => dep _ _ _ fun j hj => H j (by simp [hj]))
  have h0 (b : Bool) (x : Ω) : event b false x = 1 := by simp [event,flag]
  rw [← moment,← moment,← moment,← moment] at hv
  simp only [h0,mul_one,one_mul] at hv
  simp only [expect,law,div_mul_eq_mul_div,← Finset.sum_div] at he
  rw [div_le_div_iff_of_pos_right hz, ← mul_div_assoc,le_div_iff₀ hz] at he
  exact hv.not_ge he
