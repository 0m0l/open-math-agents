import FormalConjectures.ErdosProblems.«346»

/-! Consecutive blocks separated by jumps just below the tot of the
preceding terms. Alternating the offset at the jumps prevents a missing
subset sum in a tail from persisting across successive blocks. -/

open Finset Set Filter
open scoped Topology
noncomputable section
namespace BS

def tot (s : Finset ℕ) := ∑ x ∈ s, x
def rep (s : Finset ℕ) (v : ℕ) := ∃ t ⊆ s, tot t = v

lemma rMn {s t : Finset ℕ} {v : ℕ} (h : s ⊆ t) :
    rep s v → rep t v := fun ⟨u,hu,he⟩ => ⟨u,hu.trans h,he⟩

lemma rSg {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : rep s x :=
  ⟨{x}, by simpa using hx, by simp [tot]⟩

lemma rPr {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    rep s (x+y) :=
  ⟨{x,y}, Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy), by simp [tot,hne]⟩

lemma tUn {s t : Finset ℕ} (h : Disjoint s t) :
    tot (s ∪ t) = tot s + tot t := Finset.sum_union h

lemma tSd {s t : Finset ℕ} (h : t ⊆ s) :
    tot (s \ t) + tot t = tot s := sum_sdiff h

lemma cmp {s : Finset ℕ} {x : ℕ} : rep s x → rep s (tot s - x) := by
  rintro ⟨t,ht,rfl⟩
  exact ⟨s \ t, sdiff_subset, by have := tSd ht; omega⟩

lemma rAd {s t : Finset ℕ} {x y : ℕ} (hd : Disjoint s t)
    (hx : rep s x) (hy : rep t y) : rep (s ∪ t) (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a ∪ b, Finset.union_subset_union ha hb, tUn (hd.mono ha hb)⟩

def blk (b : ℕ) := Finset.Icc b (8*b)
def ext (b k : ℕ) := tot (Finset.Ioc (2*b) k)

lemma eSc {b k : ℕ} (h : 2*b ≤ k) :
    ext b (k+1) = ext b k + (k+1) := by
  have he : Finset.Ioc (2*b) (k+1) = insert (k+1) (Finset.Ioc (2*b) k) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  simp [ext,tot,he,add_comm]

lemma core {b x : ℕ} (hb : 2 ≤ b) (hx : b ≤ x) (hu : x < 4*b) :
    rep (Finset.Icc b (2*b)) x := by
  by_cases h : x ≤ 2*b
  · exact rSg (mem_Icc.mpr ⟨hx,h⟩)
  by_cases hh : x ≤ 3*b
  · convert rPr (s := Finset.Icc b (2*b)) (x := b) (y := x-b)
        (mem_Icc.mpr ⟨le_rfl,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) using 1; omega
  · convert rPr (s := Finset.Icc b (2*b)) (x := 2*b) (y := x-2*b)
        (mem_Icc.mpr ⟨by omega,le_rfl⟩) (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) using 1; omega

lemma fCr {b : ℕ} (hb : 2 ≤ b) {k : ℕ} (hk : 2*b ≤ k) :
    k ≤ ext b k + 2*b ∧
      ∀ x, b ≤ x → x < ext b k + 4*b → rep (Finset.Icc b k) x := by
  induction k, hk using Nat.le_induction with
  | base => simpa [ext,tot] using And.intro (le_refl (2*b)) (fun x => core (x := x) hb)
  | succ k hk ih =>
    rw [eSc hk]
    refine ⟨by omega, ?_⟩
    intro x hxl hxu
    have hs : Finset.Icc b k ⊆ Finset.Icc b (k+1) :=
      Finset.Icc_subset_Icc le_rfl (by omega)
    by_cases h : x < ext b k + 4*b
    · exact rMn hs (ih.2 x hxl h)
    obtain ⟨t,ht,he⟩ := ih.2 (x-(k+1)) (by omega) (by omega)
    have hnot : k+1 ∉ t := fun hm => by have := (mem_Icc.mp (ht hm)).2; omega
    refine ⟨insert (k+1) t, Finset.insert_subset (mem_Icc.mpr ⟨by omega, le_rfl⟩) (ht.trans hs), ?_⟩
    simp only [tot, Finset.sum_insert hnot] at he ⊢
    omega

lemma bEs {b : ℕ} (hb : 2 ≤ b) :
    10*b*b ≤ tot (blk b) ∧ tot (blk b) ≤ 2 * ext b (8*b) := by
  let lo := Finset.Icc b (2*b)
  let hi := Finset.Ioc (2*b) (8*b)
  have eq : blk b = lo ∪ hi := by
    ext x
    simp only [blk,lo,hi,Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have hd : Disjoint lo hi := Finset.disjoint_left.mpr (fun x hx hy => by
    have := (mem_Icc.mp hx).2; have := (mem_Ioc.mp hy).1; omega)
  have hcl : lo.card = b+1 := by simp [lo,Nat.card_Icc]; omega
  have hch : hi.card = 6*b := by simp [hi,Nat.card_Ioc]; omega
  have upper : tot lo ≤ (b+1)*(2*b) := by
    simpa [tot,hcl] using (sum_le_sum (s := lo) (fun x hx => (mem_Icc.mp hx).2))
  have lower : (6*b)*(2*b) ≤ tot hi := by
    simpa [tot,hch] using (sum_le_sum (s := hi) (fun x hx => (mem_Ioc.mp hx).1.le))
  rw [eq,tUn hd]
  change _ ∧ tot lo + tot hi ≤ 2 * tot hi
  constructor <;> nlinarith

lemma bIv {b x : ℕ} (hb : 2 ≤ b) (hl : b ≤ x)
    (hu : x + b ≤ tot (blk b)) : rep (blk b) x := by
  have h := (fCr hb (k := 8*b) (by omega)).2
  have ht := (bEs hb).2
  by_cases hx : x < ext b (8*b) + 4*b
  · exact h _ hl hx
  · have hr := cmp (s := blk b) (h (tot (blk b)-x) (by omega) (by omega))
    simpa [Nat.sub_sub_self (by omega : x ≤ tot (blk b))] using hr

def bump (j : ℕ) := if Even j then 0 else j

def stg : ℕ → ℕ × Finset ℕ
  | 0 => (10, ∅)
  | j+1 =>
    let (b,s) := stg j
    let u := s ∪ blk b
    (tot u - b + bump j, u)

abbrev base (j : ℕ) := (stg j).1
abbrev pref (j : ℕ) := (stg j).2

lemma pSc (j : ℕ) : pref (j+1) = pref j ∪ blk (base j) := rfl
lemma bSc (j : ℕ) :
    base (j+1) = tot (pref (j+1)) - base j + bump j := rfl

lemma inv (j : ℕ) :
    2 ≤ base j ∧ j ≤ base j ∧ (∀ x ∈ pref j, x < base j) ∧ tot (pref j) ≤ 2*base j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨hb,hj,hp,ht⟩ := ih
    have hd : Disjoint (pref j) (blk (base j)) :=
      Finset.disjoint_left.mpr fun x hx hy => (hp x hx).not_ge (mem_Icc.mp hy).1
    have hsum : tot (pref (j+1)) = tot (pref j) + tot (blk (base j)) := by
      rw [pSc,tUn hd]
    have hbig := (bEs hb).1
    have hquad : 10*base j ≤ tot (blk (base j)) := by nlinarith
    have hn := bSc j
    refine ⟨by omega, by omega, ?_, by omega⟩
    intro x hx
    rw [pSc] at hx
    rcases mem_union.mp hx with h|h
    · have := hp x h; omega
    · have := (mem_Icc.mp h).2; omega

lemma sSt (j : ℕ) :
    tot (pref (j+1)) = tot (pref j) + tot (blk (base j)) := by
  rw [pSc,tUn]
  exact Finset.disjoint_left.mpr fun x hx hy => ((inv j).2.2.1 x hx).not_ge (mem_Icc.mp hy).1

lemma grow (j : ℕ) : 9*base j*base j ≤ base (j+1) := by
  have hh := (bEs (inv j).1).1
  have hb := (inv j).1
  have hl : base j ≤ tot (pref (j+1)) := by rw [sSt]; nlinarith
  have := Nat.sub_add_cancel hl
  rw [bSc]
  have := sSt j
  nlinarith

lemma gap (j : ℕ) : 8*base j + 2 ≤ base (j+1) := by
  have := grow j; have := (inv j).1; nlinarith

lemma bMn : StrictMono base :=
  strictMono_nat_of_lt_succ fun j => by have := gap j; omega

lemma pMn : Monotone pref :=
  monotone_nat_of_le_succ fun j => by rw [pSc]; exact subset_union_left

def dom : Set ℕ := {x | ∃ j, x ∈ blk (base j)}

lemma bfr {j x : ℕ} (hx : x ∈ dom) (hl : x < base j) : x ∈ pref j := by
  obtain ⟨k,hk⟩ := hx
  have hkj : k < j := by
    have := (mem_Icc.mp hk).1
    exact bMn.lt_iff_lt.mp (by omega)
  apply pMn (show k+1 ≤ j by omega)
  rw [pSc]
  exact mem_union_right _ hk

lemma inD {j x : ℕ} (h : x ∈ pref j) : x ∈ dom := by
  induction j with
  | zero => exact False.elim (Finset.notMem_empty _ h)
  | succ j ih =>
    rw [pSc] at h
    rcases mem_union.mp h with h|h
    · exact ih h
    · exact ⟨_,h⟩

def tail (J : ℕ) := dom \ (pref J : Set ℕ)

lemma rst {J j : ℕ} (hj : J ≤ j) :
    pref (j+1) \ pref J = (pref j \ pref J) ∪ blk (base j) := by
  ext x
  rw [pSc]
  simp only [Finset.mem_sdiff,Finset.mem_union]
  have dis : x ∈ blk (base j) → x ∉ pref J := fun h hx =>
    ((inv j).2.2.1 x (pMn hj hx)).not_ge (mem_Icc.mp h).1
  tauto

lemma cnt {J j x : ℕ} (hj : J ≤ j) (hl : base j ≤ x)
    (hu : x + base j ≤ tot (pref (j+1) \ pref J)) :
    rep (pref (j+1) \ pref J) x := by
  let S := pref j \ pref J
  let b := base j
  have hd : Disjoint S (blk b) := Finset.disjoint_left.mpr (fun a ha hb =>
    ((inv j).2.2.1 a (mem_sdiff.mp ha).1).not_ge (mem_Icc.mp hb).1)
  rw [rst hj] at hu ⊢
  change x+b ≤ tot (S ∪ blk b) at hu
  rw [tUn hd] at hu
  change rep (S ∪ blk b) x
  by_cases h : x+b ≤ tot (blk b)
  · exact rMn subset_union_right (bIv (inv j).1 hl h)
  have hS : tot S ≤ 2*b := by
    have := tSd (pMn hj)
    have := (inv j).2.2.2
    dsimp [S,b]; omega
  have hb : 2 ≤ b := (inv j).1
  have high := (bEs hb).1
  have h4 : 4*b ≤ tot (blk b) := by nlinarith [Nat.mul_le_mul_left b hb]
  have hxl : b ≤ x-tot S := by omega
  have hr := bIv hb hxl (show x-tot S+b ≤ tot (blk b) by omega)
  have hs : rep S (tot S) := ⟨S,Finset.Subset.rfl,rfl⟩
  simpa [Nat.add_sub_of_le (show tot S ≤ x by omega)] using rAd hd hs hr

lemma lRp {J j x : ℕ} (h : rep (pref j \ pref J) x) : x ∈ subsetSums (tail J) := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s, fun a ha => ⟨inD (Finset.mem_sdiff.mp (hs ha)).1,
    (Finset.mem_sdiff.mp (hs ha)).2⟩, rfl⟩

/-- Complementing a missing sum in its truncated prefix gives a missing sum one
stg earlier. Their distances from the next blk starts add to the tot
removed at the beginning, plus the current offset. -/
lemma back {J i x : ℕ} (hJ : J ≤ i) (hP : tot (pref J) ≤ i)
    (hl : base (i+1) ≤ x) (hu : x < base (i+2)) (hx : x ∉ subsetSums (tail J)) :
    ∃ y, base i ≤ y ∧ y < base (i+1) ∧ y ∉ subsetSums (tail J) ∧
      (base (i+2)-x) + (base (i+1)-y) = tot (pref J) + bump (i+1) := by
  let s := pref (i+2) \ pref J
  have hs : tot s + tot (pref J) = tot (pref (i+2)) :=
    tSd (pMn (by omega))
  have hb := bSc (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at hb
  have hbi := (inv i).2.1
  have hg := gap i
  have hg' := gap (i+1)
  have hbu : bump (i+1) ≤ i+1 := by unfold bump; split <;> omega
  have hsum : base (i+1) ≤ tot (pref (i+2)) := by
    have he := (bEs (inv (i+1)).1).1
    rw [sSt]; nlinarith [(inv (i+1)).1]
  have hxs : x ≤ tot s := by omega
  let y := tot s-x
  have hy : y < base (i+1) := by
    by_contra! hc
    exact hx (lRp (cnt (J := J) (j := i+1) (by omega) hl
      (show x + base (i+1) ≤ tot s by dsimp [y] at hc; omega)))
  have heq : (base (i+2)-x) + (base (i+1)-y) = tot (pref J) + bump (i+1) := by
    dsimp [y] at *; omega
  refine ⟨y,by omega,hy,?_,heq⟩
  rintro ⟨t,ht,het⟩
  have ht' : t ⊆ s := by
    intro a ha
    have ha' := ht ha
    have hal : a ≤ y := by rw [het]; exact Finset.single_le_sum (fun n _ => Nat.zero_le n) ha
    exact Finset.mem_sdiff.mpr ⟨pMn (show i+1 ≤ i+2 by omega)
      (bfr ha'.1 (by omega)),ha'.2⟩
  have hr := cmp (show rep s y from ⟨t,ht',het.symm⟩)
  have he : tot s-y = x := by dsimp [y]; omega
  rw [he] at hr
  exact hx (lRp hr)

/-- Three consecutive deficits cannot obey the cmp equations: the
middle (odd) offset exceeds the entire deleted prefix, while both even
offsets vanish. -/
lemma neh {J k x : ℕ} (hJ : J ≤ k) (hP : tot (pref J) ≤ k)
    (hp : Even (k+3)) (hl : base (k+3) ≤ x) (hu : x < base (k+4)) :
    x ∈ subsetSums (tail J) := by
  by_contra hx
  obtain ⟨y,hly,huy,hy,ey⟩ := back (i := k+2) (by omega) (by omega) hl hu hx
  obtain ⟨z,hlz,huz,hz,ez⟩ := back (i := k+1) (by omega) (by omega) hly huy hy
  obtain ⟨w,hlw,huw,hw,ew⟩ := back hJ hP hlz huz hz
  have p2 : ¬ Even (k+2) := by rw [Nat.even_iff] at *; omega
  have p1 : Even (k+1) := by rw [Nat.even_iff] at *; omega
  simp only [Nat.add_assoc,Nat.reduceAdd,bump, if_pos hp, if_pos p1, if_neg p2] at ey ez ew
  omega

lemma tail_complete (J : ℕ) : IsAddComplete (tail J) := by
  classical
  let K := max J (tot (pref J))
  refine Filter.eventually_atTop.mpr ⟨base (K+4), fun x hx => ?_⟩
  have ex : ∃ j, x < base j := ⟨x+1,by have := (inv (x+1)).2.1; omega⟩
  let m := Nat.find ex
  have hm : x < base m := Nat.find_spec ex
  have hlm : K+4 < m := bMn.lt_iff_lt.mp (lt_of_le_of_lt hx hm)
  obtain ⟨k,hk⟩ : ∃ k, m = k+5 := ⟨m-5,by omega⟩
  have hxl : base (k+4) ≤ x := le_of_not_gt (Nat.find_min ex (show k+4 < m by omega))
  rw [hk] at hm
  have hJ : J ≤ k := by have := le_max_left J (tot (pref J)); dsimp [K] at hlm; omega
  have hP : tot (pref J) ≤ k := by have := le_max_right J (tot (pref J)); dsimp [K] at hlm; omega
  by_cases h : Even (k+4)
  · exact neh (k := k+1) (by omega) (by omega) h hxl hm
  by_contra hn
  obtain ⟨y,hly,huy,hy,_⟩ := back (i := k+3) (by omega) (by omega) hxl hm hn
  exact hy (neh hJ hP (by rw [Nat.even_iff] at *; omega) hly huy)

lemma destroyed {B : Set ℕ} (hs : B ⊆ dom) (hb : B.Infinite) :
    ¬ IsAddComplete (dom \ B) := by
  intro hc
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hc
  obtain ⟨t,ht,ht1⟩ := hb.exists_gt 1
  obtain ⟨y,hy,hy1⟩ := hb.exists_gt (8*(N+t+1))
  obtain ⟨j,hj⟩ := hs hy
  have hyb := Finset.mem_Icc.mp hj
  have hg := gap j
  let v := base (j+1)-1
  have hvl : N ≤ v := by dsimp [v]; omega
  obtain ⟨s,hs',he⟩ := hN v hvl
  have hss : s ⊆ pref (j+1) := by
    intro a ha
    have hal : a ≤ v := by rw [he]; exact Finset.single_le_sum (fun n _ => Nat.zero_le n) ha
    exact bfr (hs' ha).1 (by dsimp [v] at hal; omega)
  have hty : t ≠ y := by omega
  have hts : t ∉ s := fun h => (hs' h).2 ht
  have hys : y ∉ s := fun h => (hs' h).2 hy
  have hsub : insert t (insert y s) ⊆ pref (j+1) :=
    Finset.insert_subset (bfr (hs ht) (by omega))
      (Finset.insert_subset (bfr (hs hy) (by omega)) hss)
  have hle : tot (insert t (insert y s)) ≤ tot (pref (j+1)) :=
    Finset.sum_le_sum_of_subset hsub
  have hit : t ∉ insert y s := by simp [hty,hts]
  simp only [tot,Finset.sum_insert hit,Finset.sum_insert hys] at hle
  have he' : v = tot s := he
  change t+(y+tot s) ≤ tot (pref (j+1)) at hle
  have heq := bSc j
  dsimp [v] at he'
  omega

lemma base_mem (j : ℕ) : base j ∈ dom :=
  ⟨j,Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

lemma infinite_domain : dom.Infinite := Set.infinite_iff_exists_gt.mpr fun n =>
  ⟨base (n+1),base_mem _,by have := (inv (n+1)).2.1; omega⟩

noncomputable def seq : ℕ → ℕ := Nat.nth (· ∈ dom)
lemma seq_mono : StrictMono seq := Nat.nth_strictMono infinite_domain
lemma seq_range : Set.range seq = dom := Nat.range_nth_of_infinite infinite_domain
lemma seq_mem (n : ℕ) : seq n ∈ dom := seq_range ▸ Set.mem_range_self n

lemma seq_pos (n : ℕ) : 0 < seq n := by
  obtain ⟨j,h⟩ := seq_mem n
  have := (Finset.mem_Icc.mp h).1; have := (inv j).1; omega

lemma seq_strong : IsAddStronglyCompleteNatSeq seq := by
  intro n
  let J := seq n + 1
  apply (tail_complete J).mono
  rintro x ⟨hx,hn⟩
  have hlarge : base J ≤ x := le_of_not_gt fun h => hn (bfr hx h)
  rw [← seq_range] at hx
  obtain ⟨m,rfl⟩ := hx
  have hnm : n ≤ m := seq_mono.le_iff_le.mp (by have := (inv J).2.1; dsimp [J] at *; omega)
  exact ⟨m-n,congrArg seq (Nat.add_sub_of_le hnm)⟩

lemma first_step (j : ℕ) : ∃ i, seq i = base j ∧ seq (i+1) = base j+1 := by
  obtain ⟨i,hi⟩ := seq_range.symm ▸ base_mem j
  have h : base j+1 ∈ dom := ⟨j,Finset.mem_Icc.mpr ⟨by omega,by have := (inv j).1; omega⟩⟩
  rw [← seq_range] at h
  obtain ⟨k,hk⟩ := h
  have hik : i < k := seq_mono.lt_iff_lt.mp (by omega)
  have := seq_mono.monotone (show i+1 ≤ k by omega)
  have := seq_mono (show i < i+1 by omega)
  exact ⟨i,hi,by omega⟩

lemma last_step (j : ℕ) :
    ∃ i, seq i = 8*base j ∧ base (j+1) ≤ seq (i+1) := by
  have h : 8*base j ∈ dom := ⟨j,Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rw [← seq_range] at h
  obtain ⟨i,hi⟩ := h
  refine ⟨i,hi,le_of_not_gt fun hc => ?_⟩
  have hp := bfr (seq_mem (i+1)) hc
  rw [pSc] at hp
  have hn := seq_mono (show i < i+1 by omega)
  rcases Finset.mem_union.mp hp with hp|hp
  · have := (inv j).2.2.1 _ hp; omega
  · have := (Finset.mem_Icc.mp hp).2; omega

def ratio (n : ℕ) : ℝ := seq (n+1) / (seq n : ℝ)

lemma near_one {a : ℝ} (ha : 1 < a) : ∃ᶠ i in atTop, ratio i ≤ a := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/(a-1))
  have he := (div_lt_iff₀ (show 0 < a-1 by linarith)).mp hd
  apply frequently_atTop.mpr
  intro N
  let j := d + seq N
  obtain ⟨i,hi,hi'⟩ := first_step j
  have hj := (inv j).2.1
  have hNi : N ≤ i := seq_mono.le_iff_le.mp (by change d + seq N ≤ base j at hj; omega)
  have hd' : (d : ℝ) ≤ base j := by exact_mod_cast (show d ≤ base j by change d + seq N ≤ base j at hj; omega)
  have hb : 0 < (base j : ℝ) := by exact_mod_cast (show 0 < base j by have := (inv j).1; omega)
  refine ⟨i,hNi,?_⟩
  simp only [ratio,hi,hi',Nat.cast_add,Nat.cast_one]
  apply (div_le_iff₀ hb).mpr
  nlinarith [mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr ha.le)]

lemma lower_ratio : liminf ratio atTop = 1 := by
  have hlow : ∀ n, 1 ≤ ratio n := by
    intro n
    have hh : (0 : ℝ) < seq n := by exact_mod_cast seq_pos n
    apply (le_div_iff₀ hh).mpr
    simpa using (show (seq n : ℝ) ≤ seq (n+1) by exact_mod_cast seq_mono.monotone (show n ≤ n+1 by omega))
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,ha,ha'⟩ := exists_between h
    have hr := liminf_le_of_frequently_le (near_one ha)
      (show atTop.IsBoundedUnder (· ≥ ·) ratio from ⟨1,show ∀ᶠ n in atTop, ratio n ≥ 1 from Eventually.of_forall hlow⟩)
    linarith
  · apply le_liminf_of_le _ (Eventually.of_forall hlow)
    refine ⟨2,fun a ha => ?_⟩
    obtain ⟨n,hn,hn'⟩ := ((near_one (by norm_num : (1:ℝ) < 2)).and_eventually
      (show ∀ᶠ n in atTop, a ≤ ratio n from ha)).exists
    exact hn'.trans hn

lemma upper_ratio : limsup (fun n => seq (n+1) / (seq n : ENNReal)) atTop = ⊤ := by
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun d => le_limsup_of_frequently_le' (frequently_atTop.mpr fun N => ?_)
  let j := d + seq N
  obtain ⟨i,hi,hi'⟩ := last_step j
  have hj := (inv j).2.1
  have hNi : N ≤ i := seq_mono.le_iff_le.mp (by change d + seq N ≤ base j at hj; omega)
  have hdb : d ≤ base j := by change d + seq N ≤ base j at hj; omega
  have hbd : d * seq i ≤ seq (i+1) := by
    rw [hi]
    have hh := grow j
    nlinarith [Nat.mul_le_mul_right (8*base j) hdb]
  refine ⟨i,hNi,(ENNReal.le_div_iff_mul_le (Or.inl ?_) (Or.inl (by simp))).mpr ?_⟩
  · exact_mod_cast (seq_pos i).ne'
  · exact_mod_cast hbd

end BS

open BS in
theorem OMA.solution : type_of% @Erdos346.erdos_346.variants.example := by
  refine ⟨seq,seq_mono,seq_strong,?_,lower_ratio,upper_ratio⟩
  rw [seq_range]
  exact fun _ => destroyed
