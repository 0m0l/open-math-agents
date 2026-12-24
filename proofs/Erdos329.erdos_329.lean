import FormalConjectures.ErdosProblems.«329»

/-!
# Sparse collisions between finite difference packings

A stability criterion for the upper-density constant. Only one-against-three
interactions with earlier blocks are tested. The blocks need not be disjoint
and we impose no mixed difference constraints.
-/

open Finset Filter
open scoped Pointwise Classical

namespace SparseBlocks

variable {n m : ℕ} {A B P : Finset ℕ} {r s : ℝ}

abbrev ground (n : ℕ) := Icc 1 n

/-- Off the diagonal all signed differences are distinct. -/
def pack (B : Finset ℕ) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ x ∈ B, ∀ y ∈ B, a ≠ b →
    (a : ℤ) - b = (x : ℤ) - y → a = x ∧ b = y

lemma pack_iff : pack B ↔ IsSidon (B : Set ℕ) := by
  constructor
  · intro h a ha b hb y hy x hx he
    by_cases hab : a = b
    · exact .inl ⟨hab, by omega⟩
    obtain ⟨h₁,h₂⟩ := h a ha b hb x hx y hy hab (by omega)
    exact .inr ⟨h₁,h₂.symm⟩
  · intro h a ha b hb x hx y hy hab he
    rcases h a ha b hb y hy x hx (by omega) with h|h
    · exact (hab h.1).elim
    · exact ⟨h.1,h.2.symm⟩

lemma pack_bound (hb : B ⊆ ground n) (hp : pack B) : #B * #B ≤ 3*n := by
  let f : ℕ × ℕ → ℕ := fun p => n + p.1 - p.2
  let S := B ×ˢ B \ B.diag
  have info (p : ℕ × ℕ) (h : p ∈ S) :
      p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 := by
    simp [S, and_assoc] at h
    exact ⟨h.1,h.2.1,fun e => h.2.2 h.1 e⟩
  have he : #S ≤ #(ground (2*n)) := by
    apply card_le_card_of_injOn f
    · intro p h
      obtain ⟨ha,hb',-⟩ := info p h
      have := mem_Icc.mp (hb ha)
      have := mem_Icc.mp (hb hb')
      unfold f
      apply mem_Icc.mpr
      omega
    · rintro ⟨a,b⟩ h ⟨x,y⟩ h' eq
      obtain ⟨ha,hb',hne⟩ := info _ h
      obtain ⟨hx,hy,-⟩ := info _ h'
      have h₁ : b ≤ n := (mem_Icc.mp (hb hb')).2
      have h₂ : y ≤ n := (mem_Icc.mp (hb hy)).2
      simp only [f] at eq
      exact Prod.ext (hp a ha b hb' x hx y hy hne (by omega)).1
        (hp a ha b hb' x hx y hy hne (by omega)).2
  have hd : #(B ×ˢ B) ≤ #S + #B.diag := card_le_card_sdiff_add_card
  have h := card_le_card hb
  simp [ground] at h he
  rw [card_product,diag_card] at hd
  omega

lemma pack_real (hb : B ⊆ ground n) (hp : pack B) : (#B : ℝ) ≤ 2 * Real.sqrt n := by
  have h : (#B : ℝ) * #B ≤ 3*n := by exact_mod_cast pack_bound hb hp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity), Real.sqrt_nonneg (n:ℝ)]

noncomputable def prefixSet (A : Set ℕ) (n : ℕ) := (ground n).filter (· ∈ A)

lemma prefix_coe (A : Set ℕ) (n : ℕ) : (prefixSet A n : Set ℕ) = A ∩ Set.Icc 1 n := by
  ext x
  simp only [prefixSet, ground, mem_coe, mem_filter, mem_Icc, Set.mem_inter_iff, Set.mem_Icc]
  tauto

lemma ratio_eq (A : Set ℕ) (n : ℕ) :
    Erdos329.sqrtPartialDensity A n = (#(prefixSet A n) : ℝ) / Real.sqrt n := by
  rw [Erdos329.sqrtPartialDensity, ← prefix_coe, Set.ncard_coe_finset]

lemma ratio_nonneg (A : Set ℕ) (n : ℕ) : 0 ≤ Erdos329.sqrtPartialDensity A n := by
  rw [ratio_eq]; positivity

lemma ratio_le {A : Set ℕ} (ha : IsSidon A) (n : ℕ) :
    Erdos329.sqrtPartialDensity A n ≤ 2 := by
  rw [ratio_eq]
  by_cases hn : n = 0
  · simp [hn]
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mpr
  exact pack_real (filter_subset _ _) (pack_iff.mpr (Set.IsSidon.subset ha
    (by rw [prefix_coe];exact Set.inter_subset_left)))

lemma density_bounds {A : Set ℕ} (ha : IsSidon A) :
    0 ≤ Erdos329.sidonUpperDensity A ∧ Erdos329.sidonUpperDensity A ≤ 2 := by
  exact ⟨le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall (ratio_nonneg A)))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (ratio_le ha))),
    limsup_le_of_le (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (ratio_nonneg A))).isCoboundedUnder_le
      (Eventually.of_forall (ratio_le ha))⟩

def delta (p : ℕ × ℕ) : ℤ := (p.1:ℤ) - p.2

/-- How many ordered pairs remain after one representative per nonzero difference. -/
def excess (B : Finset ℕ) := #B.offDiag - #(B.offDiag.image delta)

lemma no_excess (h : pack B) : excess B = 0 := by
  have hi : Set.InjOn delta (B.offDiag : Set (ℕ × ℕ)) := by
    intro p hp q hq eq
    obtain ⟨hp,hp',hne⟩ := mem_offDiag.mp hp
    obtain ⟨hq,hq',-⟩ := mem_offDiag.mp hq
    obtain ⟨h₁,h₂⟩ := h _ hp _ hp' _ hq _ hq' hne eq
    exact Prod.ext h₁ h₂
  rw [excess,card_image_of_injOn hi,Nat.sub_self]

lemma clean (B : Finset ℕ) : ∃ U ⊆ B, pack U ∧ #B ≤ #U + excess B := by
  have h : Set.SurjOn delta (B.offDiag : Set (ℕ × ℕ)) (B.offDiag.image delta) := by
    intro y hy
    exact mem_image.mp hy
  obtain ⟨T,hT,hi,he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ h
  let R := (B.offDiag \ T).image Prod.fst
  have hr : #R ≤ excess B := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset hT, excess, ← he,card_image_of_injOn hi]
  have keep (a b : ℕ) (ha : a ∈ B \ R) (hb : b ∈ B \ R) (hne : a ≠ b) : (a,b) ∈ T := by
    by_contra hn
    apply (mem_sdiff.mp ha).2
    exact mem_image.mpr ⟨(a,b),mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨(mem_sdiff.mp ha).1,
      (mem_sdiff.mp hb).1,hne⟩,hn⟩,rfl⟩
  refine ⟨B \ R,sdiff_subset,?_,card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hr _)⟩
  intro a ha b hb x hx y hy hne eq
  have ep := hi (keep a b ha hb hne) (keep x y hx hy (by omega)) eq
  exact Prod.mk.inj ep

def hits (B : Finset ℕ) (a : ℕ) := B.filter fun x => a+x ∈ B+B

def crosses (B : Finset ℕ) (p : ℕ × ℕ) :=
  B.filter fun x => p.1 ≠ p.2 ∧ ∃ y ∈ B, p.1+x = p.2+y

lemma crosses_bound (h : pack B) (p : ℕ × ℕ) : #(crosses B p) ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hp,z,hz,h₁⟩ := mem_filter.mp hx
  obtain ⟨hy,-,w,hw,h₂⟩ := mem_filter.mp hy
  exact (h x hx z hz y hy w hw (by omega) (by omega)).1

lemma merge (ha : pack A) (hb : pack B) (hs : A ⊆ ground m)
    (hlo : ∀ b ∈ B, 2*m < b)
    (ht : ∀ a ∈ A, ∀ b ∈ B, a+b ∉ B+B)
    (hp : ∀ a ∈ A, ∀ x ∈ A, ∀ b ∈ B, ∀ y ∈ B, a+b = x+y → a=x) :
    pack (A ∪ B) := by
  rw [pack_iff, Set.isSidon_iff_le]
  have pair (x y : ℕ) (hx : x ∈ A ∪ B) (hy : y ∈ A ∪ B) (h : x ≤ y) :
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ B) := by
    rcases mem_union.mp hx with h1|h1 <;> rcases mem_union.mp hy with h2|h2
    · exact .inl ⟨h1,h2⟩
    · exact .inr (.inl ⟨h1,h2⟩)
    · have := (mem_Icc.mp (hs h2)).2
      have := hlo _ h1
      omega
    · exact .inr (.inr ⟨h1,h2⟩)
  intro x hx y hy z hz w hw hxy hzw he
  have low (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) : a+b ≤ 2*m := by
    have := mem_Icc.mp (hs ha)
    have := mem_Icc.mp (hs hb)
    omega
  rcases pair _ _ hx hy hxy with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases pair _ _ hz hw hzw with ⟨h3,h4⟩|⟨h3,h4⟩|⟨h3,h4⟩
  · exact (Set.isSidon_iff_le _).mp (pack_iff.mp ha) _ h1 _ h2 _ h3 _ h4 hxy hzw he
  · have := low _ _ h1 h2; have := hlo _ h4; omega
  · have := low _ _ h1 h2; have := hlo _ h4; omega
  · have := low _ _ h3 h4; have := hlo _ h2; omega
  · have := hp _ h1 _ h3 _ h2 _ h4 he
    omega
  · exact (ht _ h1 _ h2 (he.symm ▸ add_mem_add h3 h4)).elim
  · have := low _ _ h3 h4; have := hlo _ h2; omega
  · exact (ht _ h3 _ h4 (he ▸ add_mem_add h1 h2)).elim
  · exact (Set.isSidon_iff_le _).mp (pack_iff.mp hb) _ h1 _ h2 _ h3 _ h4 hxy hzw he

/-- Quantitative cleaning estimate. No bound on cross differences is assumed. -/
lemma trim (h0 : 0 ∉ B) (ha : pack A) (hs : A ⊆ ground m)
    (he : excess B ≤ (#B).sqrt) (hh : ∀ a ∈ A, #(hits B a) ≤ (#B).sqrt) :
    ∃ V ⊆ B, pack (A ∪ V) ∧
      #B ≤ #V + ((#A+1)*(#B).sqrt + #A*#A + 2*m) := by
  obtain ⟨U,hu,hp,hc⟩ := clean B
  let R := A.biUnion (hits B)
  let Q := (A ×ˢ A).biUnion (crosses U)
  have hr : #R ≤ #A*(#B).sqrt :=
    card_biUnion_le.trans ((sum_le_sum hh).trans_eq (by rw [sum_const,smul_eq_mul]))
  have hq : #Q ≤ #A*#A := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _p ∈ A ×ˢ A, 1 := sum_le_sum fun p _ => crosses_bound hp p
      _ = _ := by simp
  let V := U \ (R ∪ Q ∪ ground (2*m))
  have hv : V ⊆ U := sdiff_subset
  have hn {x : ℕ} (hx : x ∈ V) : x ∉ R ∪ Q ∪ ground (2*m) := (mem_sdiff.mp hx).2
  refine ⟨V,hv.trans hu,merge ha (pack_iff.mpr (Set.IsSidon.subset (pack_iff.mp hp) hv))
    hs ?_ ?_ ?_,?_⟩
  · intro b hb
    by_contra! hle
    have hnz : b ≠ 0 := fun e => h0 (e ▸ hu (hv hb))
    exact hn hb (mem_union_right _ (mem_Icc.mpr ⟨by omega,hle⟩))
  · intro a ha b hb hsum
    have hm : b ∈ hits B a := mem_filter.mpr
      ⟨hu (hv hb), (Finset.add_subset_add (hv.trans hu) (hv.trans hu)) hsum⟩
    exact hn hb (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a,ha,hm⟩)))
  · intro a ha x hx b hb y hy eq
    by_contra hne
    have hm : b ∈ crosses U (a,x) :=
      mem_filter.mpr ⟨hv hb,hne,y,hv hy,eq⟩
    exact hn hb (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨(a,x),mem_product.mpr ⟨ha,hx⟩,hm⟩)))
  · have h1 : #U ≤ #V + #(R ∪ Q ∪ ground (2*m)) := card_le_card_sdiff_add_card
    have h2 := card_union_le R Q
    have h3 := card_union_le (R ∪ Q) (ground (2*m))
    have h4 : #(ground (2*m)) = 2*m := by simp [ground]
    rw [Nat.add_mul,one_mul]
    omega

lemma root_top : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma error_small (hs : 0 ≤ s) (hr : s < r) (p m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ b v : ℕ, r * Real.sqrt n ≤ b →
      b ≤ v + ((p+1)*b.sqrt + p*p + 2*m) → s * Real.sqrt n ≤ v := by
  let D : ℝ := (p:ℝ)+1 + p*p + 2*m
  have hd : 0 ≤ D := by unfold D; positivity
  have hpos : 0 < r := hs.trans_lt hr
  let K : ℝ := D*r/(r-s)
  filter_upwards [root_top.eventually (eventually_ge_atTop ((K^2 + 1)/r))]
    with n hn
  intro b v hb hv
  have hkb : K^2 + 1 ≤ b := ((div_le_iff₀ hpos).mp hn).trans
    (by rwa [mul_comm])
  have hb1 : 1 ≤ Real.sqrt b := by
    have h : (1:ℝ)^2 ≤ b := by nlinarith [sq_nonneg K]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr h
  have hk : K ≤ Real.sqrt b :=
    (le_abs_self _).trans ((Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by
      rw [sq_abs]; linarith))
  have hb' : (b.sqrt : ℝ) ≤ Real.sqrt b := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le b
  have hsum : (b:ℝ) ≤ v + D * Real.sqrt b := by
    have hv' : (b:ℝ) ≤ v + (((p:ℝ)+1)*b.sqrt + p*p + 2*m) := by exact_mod_cast hv
    have h₁ := mul_le_mul_of_nonneg_left hb' (by positivity : (0:ℝ) ≤ (p:ℝ)+1)
    have h₂ := mul_le_mul_of_nonneg_left hb1 (by positivity : (0:ℝ) ≤ (p:ℝ)*p+2*m)
    unfold D
    linarith
  have hK := (div_le_iff₀ (sub_pos.mpr hr)).mp hk
  have he := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg (b:ℝ))
  have he' : D * r * Real.sqrt b ≤ b * (r-s) := by
    nlinarith [congrArg (fun x => x * (r-s)) (Real.sq_sqrt (show (0:ℝ) ≤ b by positivity))]
  apply le_of_mul_le_mul_left _ hpos
  linarith [mul_le_mul_of_nonneg_left hsum hpos.le,mul_le_mul_of_nonneg_left hb hs]

structure Node where
  pool : Finset ℕ
  level : ℕ
  age : ℕ

def start : Node := ⟨∅,0,0⟩

noncomputable def slack (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)

/-- Finite transition test. The pool remembers only previously exposed locations.
There is no constraint on how many differences repeat across two blocks. -/
def edge (r : ℝ) (v u : Node) : Prop :=
  u.level < v.level ∧ v.age = u.age+1 ∧
  ∃ B ⊆ ground v.level, v.pool = u.pool ∪ B ∧ excess B ≤ (#B).sqrt ∧
    (∀ a ∈ u.pool, #(hits B a) ≤ (#B).sqrt) ∧
    (r - slack u.age) * Real.sqrt v.level ≤ (#B:ℝ)

def alive (r : ℝ) (u : Node) : Prop := ¬Acc (edge r) u

def survives : Set ℝ := {r | 0 ≤ r ∧ alive r start}

lemma from_set {A : Set ℕ} (ha : IsSidon A) (hr : r ≤ Erdos329.sidonUpperDensity A)
    (u : Node) (hu : (u.pool : Set ℕ) ⊆ A) : alive r u := by
  intro hc
  induction hc with
  | intro u _ ih =>
    let s := r - slack u.age
    have hsr : s < r := sub_lt_self _ (by unfold slack; positivity)
    obtain ⟨t,hst,htr⟩ := exists_between hsr
    have hf := frequently_lt_of_lt_limsup
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall (ratio_nonneg A))).isCoboundedUnder_le
      (htr.trans_le hr)
    obtain ⟨n,⟨ht,hn⟩,hk⟩ := ((hf.and_eventually (eventually_gt_atTop u.level)).and_eventually
      (root_top.eventually (eventually_ge_atTop ((#u.pool:ℝ)/(t-s))))).exists
    let B := prefixSet A n \ u.pool
    have hB : (B : Set ℕ) ⊆ A := by
      intro x hx
      exact (mem_filter.mp (mem_sdiff.mp hx).1).2
    have hsub : B ⊆ ground n := sdiff_subset.trans (filter_subset _ _)
    have hsize : s * Real.sqrt n ≤ (#B:ℝ) := by
      have hn0 : 0 < n := by omega
      rw [ratio_eq,lt_div_iff₀ (by positivity : 0 < Real.sqrt n)] at ht
      have hi : #(prefixSet A n) ≤ #B + #u.pool := card_le_card_sdiff_add_card
      have hi' : (#(prefixSet A n):ℝ) ≤ #B + (#u.pool:ℝ) := by exact_mod_cast hi
      linarith [(div_le_iff₀ (sub_pos.mpr hst)).mp hk]
    have hhit (a : ℕ) (ha' : a ∈ u.pool) : hits B a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨y,hy,z,hz,he⟩ := Finset.mem_add.mp he
      rcases ha a (hu ha') y (hB hy) x (hB hx) z (hB hz) he.symm with h|h
      · exact (mem_sdiff.mp hy).2 (h.1 ▸ ha')
      · exact (mem_sdiff.mp hz).2 (h.1 ▸ ha')
    let v : Node := ⟨u.pool ∪ B,n,u.age+1⟩
    refine ih v ⟨hn,rfl,B,hsub,rfl,?_,?_,hsize⟩ ?_
    · rw [no_excess (pack_iff.mpr (Set.IsSidon.subset ha hB))]
      exact Nat.zero_le _
    · intro a ha'
      simp [hhit a ha']
    · exact by simpa [v] using Set.union_subset hu hB

lemma child {u : Node} (h : alive r u) : ∃ v, edge r v u ∧ alive r v := by
  by_contra! hn
  exact h (.intro u (fun v hv => not_not.mp (hn v hv)))

lemma skip {u : Node} (h : alive r u) (k : ℕ) :
    ∃ v, alive r v ∧ u.pool ⊆ v.pool ∧ k ≤ v.level ∧ k ≤ v.age := by
  induction k with
  | zero => exact ⟨u,h,Subset.rfl,Nat.zero_le _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨v,hv,hp,hl,ha⟩ := ih
    obtain ⟨w,⟨hg,he,B,_,hw,_⟩,hh⟩ := child hv
    refine ⟨w,hh,?_,by omega,by omega⟩
    rw [hw]
    exact hp.trans subset_union_left

structure Stage (r : ℝ) where
  raw : Node
  core : Finset ℕ
  sub : core ⊆ raw.pool
  valid : pack core
  bound : core ⊆ ground raw.level
  live : alive r raw

lemma slack_zero : Tendsto slack atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Pass over as many blocks as needed before cleaning against the current core. -/
lemma improve (x : Stage r) (hs : 0 ≤ s) (hr : s < r) :
    ∃ y : Stage r, x.core ⊆ y.core ∧ x.raw.level < y.raw.level ∧
      s * Real.sqrt y.raw.level ≤ (#y.core:ℝ) := by
  obtain ⟨t,hst,htr⟩ := exists_between hr
  obtain ⟨M,hM⟩ := eventually_atTop.mp (error_small hs hst (#x.core) x.raw.level)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (slack_zero.eventually_lt_const (sub_pos.mpr htr))
  obtain ⟨v,hv,hp,hl,ha⟩ := skip x.live (M+N+x.raw.level)
  obtain ⟨w,⟨hw,_,B,hb,he,hx,hh,hsize⟩,hw'⟩ := child hv
  have ht : t ≤ r - slack v.age := by linarith [hN v.age (by omega)]
  have hsize' := (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (w.level:ℝ))).trans hsize
  have h0 : 0 ∉ B := fun h => (by have := mem_Icc.mp (hb h); omega)
  have hsub := x.sub.trans hp
  obtain ⟨V,hV,hgood,hcount⟩ := trim h0 x.valid x.bound hx (fun a h => hh a (hsub h))
  have hlt : x.raw.level < w.level := by omega
  have hsub' : x.core ∪ V ⊆ w.pool := by rw [he]; exact union_subset_union hsub hV
  have hbound : x.core ∪ V ⊆ ground w.level :=
    union_subset (x.bound.trans (Icc_subset_Icc le_rfl hlt.le)) (hV.trans hb)
  refine ⟨⟨w,_,hsub',hgood,hbound,hw'⟩,subset_union_left,hlt,?_⟩
  apply (hM w.level (by omega) _ _ hsize' hcount).trans
  exact_mod_cast (card_le_card (show V ⊆ x.core ∪ V from subset_union_right))

lemma unite (f : ℕ → Stage r) (hm : Monotone (fun i => (f i).core)) :
    IsSidon {a | ∃ i, a ∈ (f i).core} := by
  rintro a ⟨i,hi⟩ b ⟨j,hj⟩ c ⟨k,hk⟩ d ⟨l,hl⟩ eq
  let m := i+j+k+l
  exact (pack_iff.mp (f m).valid) a (hm (show i ≤ m by omega) hi)
    b (hm (show j ≤ m by omega) hj) c (hm (show k ≤ m by omega) hk)
    d (hm (show l ≤ m by omega) hl) eq

lemma realize (hr : 0 < r) (h : alive r start) :
    ∃ A : Set ℕ, IsSidon A ∧ r ≤ Erdos329.sidonUpperDensity A := by
  let s (i : ℕ) := max 0 (r - slack i)
  have hs (i : ℕ) : s i < r := max_lt hr (sub_lt_self _ (by unfold slack; positivity))
  have ht : Tendsto s atTop (nhds r) := by
    simpa [s, max_eq_right hr.le] using (tendsto_const_nhds (x := (0:ℝ))).max
      (slack_zero.const_sub r)
  choose step hstep using fun i (x : Stage r) => improve x (le_max_left _ _) (hs i)
  let seed : Stage r := ⟨start,∅,empty_subset _,by simp [pack],empty_subset _,h⟩
  let f : ℕ → Stage r := Nat.rec seed fun i x => step i x
  have hf (i : ℕ) : (f i).core ⊆ (f (i+1)).core ∧ (f i).raw.level < (f (i+1)).raw.level ∧
      s i * Real.sqrt (f (i+1)).raw.level ≤ (#(f (i+1)).core:ℝ) := hstep i (f i)
  have hm : Monotone (fun i => (f i).core) := monotone_nat_of_le_succ (fun i => (hf i).1)
  have hl : StrictMono (fun i => (f i).raw.level) := strictMono_nat_of_lt_succ fun i => (hf i).2.1
  let A := {a | ∃ i, a ∈ (f i).core}
  have ha : IsSidon A := unite f hm
  refine ⟨A,ha,le_of_forall_lt_imp_le_of_dense fun t htr => ?_⟩
  apply le_limsup_of_frequently_le _
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (ratio_le ha)))
  apply frequently_atTop.mpr
  intro M
  obtain ⟨i,hi,ht'⟩ := ((eventually_ge_atTop M).and (ht.eventually_const_lt htr)).exists
  let n := (f (i+1)).raw.level
  have hin : i+1 ≤ n := hl.id_le (i+1)
  refine ⟨n,by omega,ht'.le.trans ?_⟩
  have hn : 0 < n := by omega
  rw [ratio_eq,le_div_iff₀ (by positivity : 0 < Real.sqrt n)]
  refine (hf i).2.2.trans ?_
  have hsub : (f (i+1)).core ⊆ prefixSet A n :=
    fun a ha => mem_filter.mpr ⟨(f (i+1)).bound ha,i+1,ha⟩
  exact_mod_cast card_le_card hsub

noncomputable def budget (A : Set ℕ) (r : ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if n+1 ∈ A ∧ (budget A r n : ℝ) + 1 ≤ r * Real.sqrt (↑(n+1:ℕ)) then
      budget A r n + 1 else budget A r n

def thin (A : Set ℕ) (r : ℝ) : Set ℕ :=
  {n | n ∈ A ∧ (budget A r (n-1) : ℝ) + 1 ≤ r * Real.sqrt n}

lemma count_thin (A : Set ℕ) (r : ℝ) (n : ℕ) :
    #(prefixSet (thin A r) n) = budget A r n := by
  induction n with
  | zero => simp [budget,prefixSet,ground]
  | succ n ih =>
    have h : ground (n+1) = insert (n+1) (ground n) := by
      ext x; simp [ground]; omega
    have hn : n+1 ∉ prefixSet (thin A r) n := by simp [prefixSet,ground]
    rw [prefixSet,h, filter_insert]
    change #(if n+1 ∈ thin A r then insert (n+1) (prefixSet (thin A r) n)
      else prefixSet (thin A r) n) = _
    rw [budget]
    simp only [thin,Set.mem_ofPred_eq,Nat.add_sub_cancel] at *
    split <;> simp_all

lemma budget_le (A : Set ℕ) (hr : 0 ≤ r) (n : ℕ) : (budget A r n:ℝ) ≤ r * Real.sqrt n := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    rw [budget]
    split
    · rename_i h
      rw [Nat.cast_add,Nat.cast_one]; exact h.2
    · exact ih.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)) hr)

/-- A greedy subsequence attains any prescribed lower level. If the budget
were asymptotically underspent, it would eventually accept every term. -/
lemma lower_level {A : Set ℕ} (ha : IsSidon A) (hr : 0 ≤ r)
    (hd : r ≤ Erdos329.sidonUpperDensity A) :
    Erdos329.sidonUpperDensity (thin A r) = r := by
  let B := thin A r
  have hb : IsSidon B := Set.IsSidon.subset ha (fun _ h => h.1)
  apply le_antisymm
  · apply limsup_le_of_le (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (ratio_nonneg B))).isCoboundedUnder_le
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ratio_eq,count_thin]
    exact (div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mpr (budget_le A hr n)
  by_contra! h
  obtain ⟨s,hs,hsr⟩ := exists_between h
  have he := eventually_lt_of_limsup_lt hs
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (ratio_le hb)))
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (root_top.eventually
    (eventually_ge_atTop (1/(r-s))))
  let K := M+N+1
  have hall (a : ℕ) (hA : a ∈ A) (hk : K ≤ a) : a ∈ B := by
    have he' := hM a (by omega)
    have ha' : 0 < a := by omega
    rw [ratio_eq,div_lt_iff₀ (by positivity : 0 < Real.sqrt a)] at he'
    have hle : (budget A r (a-1):ℝ) ≤ #(prefixSet B a) := by
      rw [← count_thin]
      exact_mod_cast (card_le_card (filter_subset_filter _ (Icc_subset_Icc
        (le_refl (1:ℕ)) (Nat.sub_le a 1))))
    exact ⟨hA,by linarith [(div_le_iff₀ (sub_pos.mpr hsr)).mp (hN a (by omega))]⟩
  obtain ⟨t,hst,htr⟩ := exists_between hsr
  apply (not_lt_of_ge hd)
  refine lt_of_le_of_lt (limsup_le_of_le
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (ratio_nonneg A))).isCoboundedUnder_le
    ?_) htr
  filter_upwards [he,(root_top.const_div_atTop (K:ℝ)).eventually_lt_const
    (sub_pos.mpr hst),eventually_gt_atTop 0] with n hbn hkn hn
  have hsub : prefixSet A n ⊆ prefixSet B n ∪ ground K := by
    intro a ha
    obtain ⟨hag,ha'⟩ := mem_filter.mp ha
    by_cases hk : K ≤ a
    · exact mem_union_left _ (mem_filter.mpr ⟨hag,hall a ha' hk⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp hag).1,(not_le.mp hk).le⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [show #(ground K) = K by simp [ground]] at hcard
  have hi : (#(prefixSet A n):ℝ) ≤ #(prefixSet B n) + (K:ℝ) := by exact_mod_cast hcard
  rw [ratio_eq] at hbn ⊢
  apply (div_le_div_of_nonneg_right hi (Real.sqrt_nonneg _)).trans
  rw [add_div]
  linarith

def spectrum : Set ℝ := {Erdos329.sidonUpperDensity A | (A : Set ℕ) (_ : IsSidon A)}

lemma empty_ok : IsSidon (∅ : Set ℕ) := by
  intro a ha
  exact False.elim ha

/-- Exact spectrum theorem, including the possible endpoint. -/
theorem stability : spectrum = survives := by
  ext r
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact ⟨(density_bounds hA).1,from_set hA le_rfl start (by simp [start])⟩
  · rintro ⟨hr,h⟩
    obtain ⟨A,ha,hd⟩ : ∃ A : Set ℕ, IsSidon A ∧ r ≤ Erdos329.sidonUpperDensity A := by
      rcases hr.eq_or_lt with e|hp
      · exact ⟨∅,empty_ok,e.symm.trans_le (density_bounds empty_ok).1⟩
      · exact realize hp h
    exact ⟨thin A r,Set.IsSidon.subset ha (fun _ hx => hx.1),lower_level ha hr hd⟩

theorem length_eq : sSup spectrum = (MeasureTheory.volume survives).toReal := by
  have hne : spectrum.Nonempty := ⟨_,∅,empty_ok,rfl⟩
  have hb : BddAbove spectrum := by
    refine ⟨2,?_⟩
    rintro _ ⟨A,ha,rfl⟩
    exact (density_bounds ha).2
  have hn : 0 ≤ sSup spectrum := (density_bounds empty_ok).1.trans
    (le_csSup hb ⟨∅,empty_ok,rfl⟩)
  have hl : Set.Ico 0 (sSup spectrum) ⊆ survives := by
    rintro t ⟨ht,hlt⟩
    obtain ⟨_,⟨A,ha,rfl⟩,h⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨ht,from_set ha h.le start (by simp [start])⟩
  have hu : survives ⊆ Set.Icc 0 (sSup spectrum) :=
    fun _ h => ⟨h.1,le_csSup hb (stability.symm ▸ h)⟩
  have h₁ := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hl
  have h₂ := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hu
  rw [Real.volume_Ico,sub_zero] at h₁
  rw [Real.volume_Icc,sub_zero] at h₂
  rw [le_antisymm h₂ h₁,ENNReal.toReal_ofReal hn]

end SparseBlocks

/-- Length of the survival region for the sparse collision tests. -/
noncomputable def OMA.answer : ℝ :=
  (MeasureTheory.volume SparseBlocks.survives).toReal

theorem OMA.solution :
    Erdos329.erdos_329.answer = OMA.answer → type_of% @Erdos329.erdos_329 := by
  intro e
  rw [e]
  exact SparseBlocks.length_eq
