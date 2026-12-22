import OMAReductions.R_mo_415994_R1
import Mathlib

-- Credit: @Qwert-ly
/-!
# Prime necklaces for the binary constructor

The machine emits a unary size and a row-major adjacency matrix.
Zero contributions are pendant cycles. The other blocks form a series
chain closed by a path of length k. The right fold accumulates the
product of primes and the count including the closing path.
-/

namespace OMA.R_mo_415994_R1_H2_R1

open OMA.S_mo_415994

def H1 : Prop :=
  ∃ C d : ℕ, ∀ b : ℕ, 2 ≤ b →
    2 ^ b ≤ ∏ p ∈ (Finset.range (C * (b + 1) ^ d + 1)).filter
      (fun p => 17 ≤ p ∧ p.Prime ∧ p % 12 = 5), p

def H2 : Prop := ∀ C d : ℕ, (∀ b : ℕ, 2≤b →
  2^b ≤ ∏ p ∈ (Finset.range (C*(b+1)^d+1)).filter
    (fun p => 17≤p ∧ p.Prime ∧ p%12=5), p) →
  ∃ (select : ℕ → Finset ℕ) (build : List Bool → List Bool),
  Nonempty (Turing.TM2ComputableInPolyTime id id build) ∧ ∀ N : ℕ, 3≤N →
  let s := select N
  (∀ p ∈ s, p.Prime ∧ p%12=5) ∧ (∏ p ∈ s,p)*(3+∑ p ∈ s,p)≤N ∧
  ((∃ (f : ℕ → ℕ) (k : ℕ), (∀ p ∈ s, ((∃ j, 2*j≤p ∧ f p=j*(p-j)) ∨
    (∃ j, j≤p/3 ∧ f p=j*(p-3*j)) ∨
    (∃ j, j≤p/3 ∧ f p=3*j*(p/3-j)+2*(p/3)+1))) ∧ 3≤k ∧
    N=k*(∏ p ∈ s,p)+∑ p ∈ s,(∏ q ∈ s.erase p,q)*f p) →
  ∃ (z : List ℕ) (l : List (ℕ × ℕ × ℕ)) (k : ℕ), 3≤k ∧
  let a := (z.map fun p => p-1).sum
  let r := (z.map (fun p => (p,0,p-1)) ++ l).foldl
    (fun (o,E) (p,m,j) =>
      let n := if m=0 then p else p/3+2
      let t := Equiv.swap 0 (if m=2 then n-1 else 0)
      let g := fun i => o + Equiv.swap (t j) (n-1) (t i)
      (o+n-1, ((List.range n).map fun i => (g i,g ((i+1)%n))) ++
        (if m=0 then E else (g 0,g (n-2))::E))) ((0,[]) : ℕ × List (ℕ × ℕ))
  let v := r.1+k
  let e := (a,v-1)::(((List.range (k-1)).map fun i => (r.1+i,r.1+i+1)) ++ r.2)
  (∀ p ∈ z, 17≤p ∧ p.Prime ∧ p%12=5) ∧
  (∀ x ∈ l, let (p,m,j) := x; 17≤p ∧ p.Prime ∧ p%12=5 ∧ m≤2 ∧ (m=2 ∨ 1≤j) ∧
    (if m=0 then 2*j≤p else j≤p/3)) ∧
  N=z.prod*(l.foldr (fun (p,m,j) (P,B) =>
    (p*P,p*B+P*(if m=0 then j*(p-j) else if m=1 then j*(p-3*j)
      else 3*j*(p/3-j)+2*(p/3)+1))) (1,k)).2 ∧
  build N.bits=List.replicate v true ++ [false] ++
    (List.ofFn fun i : Fin v => List.ofFn fun j : Fin v =>
      i != j && (e.contains (i.val,j.val) || e.contains (j.val,i.val))).flatten)

section Helpers

private abbrev Block := ℕ × ℕ × ℕ
private abbrev Edges := List (ℕ × ℕ)

private def labels (n u j : ℕ) : Equiv.Perm ℕ :=
  let t := Equiv.swap 0 u
  t.trans (Equiv.swap (t j) (n-1))

private theorem swap_lt {a b x n : ℕ} (ha : a < n) (hb : b < n) (hx : x < n) :
    Equiv.swap a b x < n := by
  by_cases h : x = a
  · subst x
    simpa using hb
  by_cases g : x = b
  · subst x
    simpa using ha
  rw [Equiv.swap_apply_of_ne_of_ne h g]
  exact hx

private theorem labels_lt {n u j i : ℕ} (hu : u < n) (hj : j < n) (hi : i < n) :
    labels n u j i < n := by
  have hz : 0 < n := by omega
  exact swap_lt (swap_lt hz hu hj) (by omega : n-1 < n) (swap_lt hz hu hi)

private theorem labels_ends {n u j : ℕ} (hn : 1 < n) (hne : j ≠ u) :
    labels n u j u = 0 ∧ labels n u j j = n-1 := by
  let t := Equiv.swap 0 u
  have ht : t u = 0 := Equiv.swap_apply_right _ _
  have hj : 0 ≠ t j := by
    rw [← ht]
    exact fun h => hne (t.injective h.symm)
  change Equiv.swap (t j) (n-1) (t u) = 0 ∧ Equiv.swap (t j) (n-1) (t j) = n-1
  rw [ht, Equiv.swap_apply_of_ne_of_ne hj (by omega : 0 ≠ n-1)]
  exact ⟨rfl, Equiv.swap_apply_left _ _⟩

private def extend : ℕ × Edges → Block → ℕ × Edges :=
  fun (o,E) (p,m,j) =>
    let n := if m=0 then p else p/3+2
    let g := fun i => o + labels n (if m=2 then n-1 else 0) j i
    (o+n-1, ((List.range n).map fun i => (g i,g ((i+1)%n))) ++
      (if m=0 then E else (g 0,g (n-2))::E))

private def chain (z : List ℕ) (l : List Block) : ℕ × Edges :=
  (z.map (fun p => (p,0,p-1)) ++ l).foldl extend (0,[])

private def mid (z : List ℕ) := (z.map fun p => p-1).sum

private def size (z : List ℕ) (l : List Block) (k : ℕ) := (chain z l).1+k

private def edges (z : List ℕ) (l : List Block) (k : ℕ) : Edges :=
  let r := chain z l
  (mid z,size z l k-1)::(((List.range (k-1)).map fun i => (r.1+i,r.1+i+1)) ++ r.2)

private def entry {v : ℕ} (e : Edges) (i j : Fin v) : Bool :=
  i != j && (e.contains (i.val,j.val) || e.contains (j.val,i.val))

private def necklaceGraph (z : List ℕ) (l : List Block) (k : ℕ) :
    SimpleGraph (Fin (size z l k)) where
  Adj i j := entry (edges z l k) i j = true
  symm := by
    constructor
    intro i j h
    simpa [entry, ne_comm, or_comm] using h
  loopless := by
    constructor
    intro i
    simp [entry]

private def necklaceBits (z : List ℕ) (l : List Block) (k : ℕ) : List Bool :=
  let v := size z l k
  List.replicate v true ++ [false] ++
    (List.ofFn fun i : Fin v => List.ofFn fun j : Fin v =>
      entry (edges z l k) i j).flatten

private theorem encode_necklace (z : List ℕ) (l : List Block) (k : ℕ) :
    encode (necklaceGraph z l k) = necklaceBits z l k := by
  classical
  have h (i j : Fin (size z l k)) :
      decide ((necklaceGraph z l k).Adj i j) = entry (edges z l k) i j := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    rfl
  unfold encode necklaceBits
  simp only [h]

private def validZero (z : List ℕ) : Prop :=
  ∀ p ∈ z, 17≤p ∧ p.Prime ∧ p%12=5

private def valid (l : List Block) : Prop :=
  ∀ x ∈ l, let (p,m,j) := x
           17≤p ∧ p.Prime ∧ p%12=5 ∧ m≤2 ∧ (m=2 ∨ 1≤j) ∧
           (if m=0 then 2*j≤p else j≤p/3)

private theorem prefix_end (z : List ℕ) (hz : validZero z) (s : ℕ × Edges) :
    ((z.map (fun p => (p,0,p-1))).foldl extend s).1 = s.1 + mid z := by
  induction z generalizing s with
  | nil => simp [mid]
  | cons p z ih =>
    have hp := (hz p (by simp)).1
    have ht : validZero z := fun q hq => hz q (by simp [hq])
    simp only [List.map_cons, List.foldl_cons, ih ht]
    simp only [extend, if_true, mid, List.map_cons, List.sum_cons]
    omega

private theorem chain_mono (l : List Block) (hl : valid l) (s : ℕ × Edges) :
    s.1 ≤ (l.foldl extend s).1 := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons b l ih =>
    obtain ⟨p,m,j⟩ := b
    have hp : 17 ≤ p := (hl (p,m,j) (by simp)).1
    have ht : valid l := fun q hq => hl q (by simp [hq])
    refine le_trans ?_ (ih ht (extend s (p,m,j)))
    simp only [extend]
    split_ifs <;> omega

private theorem closure_position {z : List ℕ} {l : List Block} {k : ℕ}
    (hz : validZero z) (hl : valid l) (hk : 3 ≤ k) :
    mid z < (chain z l).1 + (k-2) ∧
    (chain z l).1 + (k-2) + 1 = size z l k - 1 := by
  have h : mid z ≤ (chain z l).1 := by
    rw [chain, List.foldl_append]
    refine le_trans ?_ (chain_mono l hl _)
    rw [prefix_end z hz]
    simp
  unfold size
  omega

private def contribution : Block → ℕ :=
  fun (p,m,j) => if m=0 then j*(p-j) else if m=1 then j*(p-3*j)
    else 3*j*(p/3-j)+2*(p/3)+1

private def totals (l : List Block) (k : ℕ) : ℕ × ℕ :=
  l.foldr (fun (p,m,j) (P,B) => (p*P,p*B+P*contribution (p,m,j))) (1,k)

private def weightSum : List Block → ℕ
  | [] => 0
  | b::l => b.1 * weightSum l + (l.map Prod.fst).prod * contribution b

private theorem totals_eq (l : List Block) (k : ℕ) :
    totals l k = ((l.map Prod.fst).prod,k*(l.map Prod.fst).prod + weightSum l) := by
  induction l with
  | nil => simp [totals, weightSum]
  | cons b l ih =>
    obtain ⟨p,m,j⟩ := b
    unfold totals at *
    simp only [List.foldr_cons, ih, List.map_cons, List.prod_cons, weightSum]
    congr 1
    ring

private theorem mode_one_sum {p L j : ℕ} (hp : p = 3*L+2) (hj : j ≤ L) :
    j*(L+2-j) + 2*j*(L-j) = j*(p-3*j) := by
  rw [show p-3*j = (L+2-j)+2*(L-j) by omega]
  ring

private theorem mode_two_sum {L j : ℕ} (hj : j ≤ L) :
    (j+1)*(L+1-j) + 2*j*(L-j) + L = 3*j*(L-j)+2*L+1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j+d+1-j = d+1 by omega, show j+d-j = d by omega]
  ring

-- An edge is indexed by its two endpoints in increasing order.
private abbrev Label {v : ℕ} (G : SimpleGraph (Fin v)) :=
  {e : Fin v × Fin v // e.1 < e.2 ∧ G.Adj e.1 e.2}

private def selected {v : ℕ} (G H : SimpleGraph (Fin v)) : Set (Label G) :=
  {e | H.Adj e.val.1 e.val.2}

private def subgraph {v : ℕ} (G : SimpleGraph (Fin v)) (S : Set (Label G)) :
    SimpleGraph (Fin v) where
  Adj i j := ∃ e ∈ S, (e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i)
  symm := by
    constructor
    rintro i j ⟨e,he,h⟩
    exact ⟨e,he,h.symm⟩
  loopless := by
    constructor
    rintro i ⟨e,_,h⟩
    have h' : e.val.1 = i ∧ e.val.2 = i := h.elim id id
    exact (ne_of_lt e.property.1) (h'.1.trans h'.2.symm)

private theorem subgraph_le {v : ℕ} (G : SimpleGraph (Fin v)) (S : Set (Label G)) :
    subgraph G S ≤ G := by
  rintro i j ⟨e,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact e.property.2
  · exact e.property.2.symm

private theorem recover_labels {v : ℕ} (G : SimpleGraph (Fin v)) (S : Set (Label G)) :
    selected G (subgraph G S) = S := by
  ext e
  constructor
  · rintro ⟨f,hf,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩
    · have he : f = e := Subtype.ext (Prod.ext h₁ h₂)
      exact he ▸ hf
    · have h := f.property.1
      rw [h₁,h₂] at h
      exact (not_lt_of_ge e.property.1.le h).elim
  · exact fun he => ⟨e,he,Or.inl ⟨rfl,rfl⟩⟩

private theorem recover_graph {v : ℕ} {G H : SimpleGraph (Fin v)} (h : H ≤ G) :
    subgraph G (selected G H) = H := by
  ext i j
  constructor
  · rintro ⟨e,he,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact he
    · exact H.adj_symm he
  · intro hij
    rcases lt_or_gt_of_ne hij.ne with hlt | hgt
    · exact ⟨⟨(i,j),hlt,h hij⟩,hij,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨(j,i),hgt,h hij.symm⟩,hij.symm,Or.inr ⟨rfl,rfl⟩⟩

private def treeEquiv {v : ℕ} (G : SimpleGraph (Fin v)) :
    {H : SimpleGraph (Fin v) // H ≤ G ∧ H.IsTree} ≃
      {S : Set (Label G) // (subgraph G S).IsTree} where
  toFun H := ⟨selected G H.val, by rw [recover_graph H.property.1]; exact H.property.2⟩
  invFun S := ⟨subgraph G S.val,subgraph_le G S.val,S.property⟩
  left_inv H := Subtype.ext (recover_graph H.property.1)
  right_inv S := Subtype.ext (recover_labels G S.val)

private theorem count_by_labels {v : ℕ} (G : SimpleGraph (Fin v)) :
    spanningTrees G = Nat.card {S : Set (Label G) // (subgraph G S).IsTree} :=
  Nat.card_congr (treeEquiv G)

-- Splitting an interval at a chosen terminal gives a rectangular set of cut pairs.
private abbrev Cuts (n j : ℕ) :=
  {c : ℕ × ℕ // c.1 < j ∧ j ≤ c.2 ∧ c.2 < n}

private def cutEquiv (n j : ℕ) : Cuts n j ≃ Fin j × Fin (n-j) where
  toFun c := (⟨c.val.1,c.property.1⟩,⟨c.val.2-j,by
    have := c.property.2
    omega⟩)
  invFun c := ⟨(c.1.val,j+c.2.val),c.1.isLt,by omega,by omega⟩
  left_inv := by
    rintro ⟨⟨a,b⟩,ha,hb,hc⟩
    apply Subtype.ext
    exact Prod.ext rfl (Nat.add_sub_of_le hb)
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext
    · rfl
    · apply Fin.ext
      exact Nat.add_sub_cancel_left j b.val

private theorem cut_card (n j : ℕ) : Nat.card (Cuts n j) = j*(n-j) := by
  rw [Nat.card_congr (cutEquiv n j), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private abbrev ThetaTrees (L : ℕ) := Fin (L+2) ⊕ (Fin L × Fin 2)

private abbrev ThetaCuts (L j : ℕ) (w : Bool) : Type :=
  if w then Cuts (L+2) (j+1) ⊕ (Cuts L j × Fin 2) ⊕ Fin L
  else Cuts (L+2) j ⊕ (Cuts L j × Fin 2)

private theorem theta_trees {p : ℕ} (hp : p%12 = 5) :
    Nat.card (ThetaTrees (p/3)) = p := by
  simp only [ThetaTrees, Nat.card_sum, Nat.card_prod, Nat.card_fin]
  omega

private theorem theta_cuts {p j : ℕ} (hp : p%12 = 5) (hj : j ≤ p/3) (w : Bool) :
    Nat.card (ThetaCuts (p/3) j w) = contribution (p,if w then 2 else 1,j) := by
  haveI (n i : ℕ) : Finite (Cuts n i) := Finite.of_injective _ (cutEquiv n i).injective
  cases w
  · simp [ThetaCuts, Nat.card_sum, Nat.card_prod, cut_card, contribution]
    convert mode_one_sum (p := p) (by omega) hj using 1 <;> ring
  · simp [ThetaCuts, Nat.card_sum, Nat.card_prod, cut_card, contribution]
    linarith [mode_two_sum hj]

private abbrev Point := ℝ × ℝ

private def line (a b c : ℝ) (x : Point) := a*x.1 + b*x.2 + c

private theorem line_mix {s t : ℝ} (h : s+t=1) (a b c : ℝ) (x y : Point) :
    line a b c (s • x + t • y) = s*line a b c x + t*line a b c y := by
  simp only [line, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination -c * h

private theorem segment_side {a b c : ℝ} {x y z : Point}
    (hx : line a b c x ≤ 0) (hy : line a b c y ≤ 0)
    (hz : z ∈ segment ℝ x y) : line a b c z ≤ 0 := by
  obtain ⟨s,t,hs,ht,h,rfl⟩ := hz
  rw [line_mix h]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hx)
    (mul_nonpos_of_nonneg_of_nonpos ht hy)

private theorem interior_side {a b c : ℝ} {x y z : Point}
    (hx : line a b c x ≤ 0) (hy : line a b c y ≤ 0)
    (hxy : line a b c x < 0 ∨ line a b c y < 0)
    (hz : z ∈ openSegment ℝ x y) : line a b c z < 0 := by
  obtain ⟨s,t,hs,ht,h,rfl⟩ := hz
  rw [line_mix h]
  rcases hxy with h₁|h₂
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs h₁)
      (mul_nonpos_of_nonneg_of_nonpos ht.le hy)
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hs.le hx)
      (mul_neg_of_pos_of_neg ht h₂)

private def separates (x y u v : Point) : Prop :=
  ∃ a b c : ℝ, line a b c x ≤ 0 ∧ line a b c y ≤ 0 ∧
    (line a b c x < 0 ∨ line a b c y < 0) ∧
    0 ≤ line a b c u ∧ 0 ≤ line a b c v

private theorem separated_edges {x y u v : Point} (h : separates x y u v) :
    Disjoint (openSegment ℝ x y) (openSegment ℝ u v) := by
  obtain ⟨a,b,c,hx,hy,hxy,hu,hv⟩ := h
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hn := interior_side hx hy hxy hz
  obtain ⟨s,t,hs,ht,he,rfl⟩ := hw
  rw [line_mix he] at hn
  exact hn.not_ge (add_nonneg (mul_nonneg hs.le hu) (mul_nonneg ht.le hv))

private theorem planar_of_lines {v : ℕ} {G : SimpleGraph (Fin v)}
    (p : Fin v → Point) (hi : Function.Injective p)
    (hv : ∀ i j k, G.Adj i j → k ≠ i → k ≠ j →
      ∃ a b c : ℝ, line a b c (p i) ≤ 0 ∧ line a b c (p j) ≤ 0 ∧ 0 < line a b c (p k))
    (he : ∀ i j k l, G.Adj i j → G.Adj k l → s(i,j) ≠ s(k,l) →
      separates (p i) (p j) (p k) (p l) ∨ separates (p k) (p l) (p i) (p j)) :
    IsPlanar G := by
  refine ⟨p,hi,?_,?_⟩
  · intro i j k hij hki hkj hmem
    obtain ⟨a,b,c,h₁,h₂,h₃⟩ := hv i j k hij hki hkj
    exact h₃.not_ge (segment_side h₁ h₂ hmem)
  · intro i j k l hij hkl hne
    rcases he i j k l hij hkl hne with h|h
    · exact separated_edges h
    · exact (separated_edges h).symm

private def arc (i σ t : ℝ) : Point := (i+t,σ*t*(1-t))

private noncomputable def sample (i : ℝ) (n m h : ℕ) : Point :=
  if h ≤ m then arc i 1 ((h : ℝ)/m)
  else arc i (-1) (((n-h : ℕ) : ℝ)/(n-m : ℕ))

private theorem sample_first (i : ℝ) (n m : ℕ) :
    sample i n m 0 = (i,0) := by simp [sample, arc]

private theorem sample_last (i : ℝ) (n m : ℕ) (hm : 0 < m) :
    sample i n m m = (i+1,0) := by
  have h : (m : ℝ) ≠ 0 := by positivity
  simp [sample, arc, div_self h]

private theorem lower_parameter {n m h : ℕ} (hm : m < h) (hn : h < n) :
    0 < ((n-h : ℕ) : ℝ)/(n-m : ℕ) ∧ ((n-h : ℕ) : ℝ)/(n-m : ℕ) < 1 := by
  have hd : (0 : ℝ) < (n-m : ℕ) := by exact_mod_cast (show 0 < n-m by omega)
  constructor
  · exact div_pos (by exact_mod_cast (show 0 < n-h by omega)) hd
  · rw [div_lt_iff₀ hd, one_mul]
    exact_mod_cast (show n-h < n-m by omega)

private theorem sample_upper {i : ℝ} {n m h : ℕ} (hm : 0 < m) (hh : h ≤ m) :
    0 ≤ (sample i n m h).2 := by
  have hd : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : (h : ℝ)/m ≤ 1 := by
    rw [div_le_iff₀ hd, one_mul]
    exact_mod_cast hh
  rw [sample, if_pos hh]
  simp only [arc, one_mul]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)

private theorem sample_lower {i : ℝ} {n m h : ℕ} (hm : m < h) (hn : h < n) :
    (sample i n m h).2 < 0 := by
  obtain ⟨ht,hu⟩ := lower_parameter hm hn
  rw [sample, if_neg hm.not_ge]
  simp only [arc, neg_one_mul]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (sub_pos.mpr hu)

private theorem cancel_denominator {x y d : ℝ} (hd : d ≠ 0) (h : x/d = y/d) :
    x = y := by
  have he := congrArg (fun a => a*d) h
  simpa only [div_mul_cancel₀ _ hd] using he

private theorem sample_injective (i : ℝ) {n m : ℕ} (hm : 0 < m) (hn : m < n) :
    Function.Injective (fun h : Fin n => sample i n m h.val) := by
  intro a b hab
  change sample i n m a.val = sample i n m b.val at hab
  have hx := congrArg Prod.fst hab
  have hy := congrArg Prod.snd hab
  apply Fin.ext
  by_cases ha : a.val ≤ m
  · by_cases hb : b.val ≤ m
    · simp only [sample, if_pos ha, if_pos hb, arc, add_right_inj] at hx
      have hd : (m : ℝ) ≠ 0 := by positivity
      exact_mod_cast (cancel_denominator hd hx)
    · have hneg := sample_lower (i := i) (lt_of_not_ge hb) b.isLt
      rw [← hy] at hneg
      exact (hneg.not_ge (sample_upper hm ha)).elim
  · by_cases hb : b.val ≤ m
    · have hneg := sample_lower (i := i) (lt_of_not_ge ha) a.isLt
      rw [hy] at hneg
      exact (hneg.not_ge (sample_upper hm hb)).elim
    · simp only [sample, if_neg ha, if_neg hb, arc, add_right_inj] at hx
      have hd : ((n-m : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show n-m ≠ 0 by omega)
      have eq : n-a.val = n-b.val := by exact_mod_cast (cancel_denominator hd hx)
      omega

private noncomputable def roof (A D : ℝ) : Point := ((A+D)/2,D-A)

private theorem roof_lines (A D : ℝ) :
    line (-2) 1 (2*A) (roof A D) = 0 ∧ line 2 1 (-2*D) (roof A D) = 0 := by
  simp only [line, roof]
  constructor <;> ring

private theorem arc_below_roof {A D i σ t : ℝ}
    (ha : A ≤ i) (hd : i+1 ≤ D) (hs : σ ≤ 1)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    line (-2) 1 (2*A) (arc i σ t) ≤ -t ∧
    line 2 1 (-2*D) (arc i σ t) ≤ -(1-t) := by
  have h := mul_le_mul_of_nonneg_right hs (mul_nonneg ht (sub_nonneg.mpr hu))
  simp only [line, arc]
  constructor <;> nlinarith [sq_nonneg t, sq_nonneg (1-t)]

private theorem secant_value {σ : ℝ} (hs : σ^2 = 1) (i r s t : ℝ) :
    line (r+s-1) σ ((1-r-s)*i-r*s) (arc i σ t) = -(t-r)*(t-s) := by
  simp only [line, arc]
  linear_combination t*(1-t)*hs

private theorem secant_strict {σ i r s t : ℝ} (hs : σ^2 = 1) (hrs : r < s)
    (ht : t < r ∨ s < t) :
    line (r+s-1) σ ((1-r-s)*i-r*s) (arc i σ t) < 0 := by
  rw [secant_value hs]
  rcases ht with h|h
  · exact mul_neg_of_pos_of_neg (neg_pos.mpr (sub_neg.mpr h)) (sub_neg.mpr (h.trans hrs))
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (hrs.trans h))) (sub_pos.mpr h)

private theorem opposite_strict {σ i r s t : ℝ} (hs : σ^2 = 1)
    (hr : 0 ≤ r) (hrs : r < s) (hu : s ≤ 1) (ht : 0 < t) (hv : t < 1) :
    line (r+s-1) σ ((1-r-s)*i-r*s) (arc i (-σ) t) < 0 := by
  have h₁ := mul_nonneg (mul_nonneg hr (hr.trans hrs.le)) (sub_nonneg.mpr hv.le)
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hrs.le.trans hu))
    (sub_nonneg.mpr hu)) ht.le
  have h₃ := mul_pos ht (sub_pos.mpr hv)
  simp only [line, arc]
  linear_combination -t*(1-t)*hs + h₁ + h₂ + h₃

-- Work with the directed edge list until the final passage to the simple graph.
private def Inside (p : ℕ → Point) (e : ℕ × ℕ) (x : Point) :=
  x ∈ openSegment ℝ (p e.1) (p e.2)

private def ClearDrawing (p : ℕ → Point) (a b : ℕ) (E : Edges) : Prop :=
  (∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → p i = p j → i = j) ∧
  (∀ e ∈ E, ∀ x, Inside p e x → ∀ i, a ≤ i → i ≤ b → x ≠ p i) ∧
  (∀ e ∈ E, ∀ f ∈ E, ∀ x, Inside p e x → Inside p f x → e = f ∨ e = f.swap)

private theorem join_clear {p : ℕ → Point} {a b c : ℕ} {E F : Edges} {B : ℝ}
    (h : ClearDrawing p a b E) (g : ClearDrawing p b c F)
    (l : ∀ i, a ≤ i → i ≤ b → (p i).1 ≤ B ∧ ((p i).1 = B → i = b))
    (r : ∀ i, b ≤ i → i ≤ c → B ≤ (p i).1 ∧ ((p i).1 = B → i = b))
    (s : ∀ e ∈ E, ∀ x, Inside p e x → x.1 < B)
    (t : ∀ e ∈ F, ∀ x, Inside p e x → B < x.1) :
    ClearDrawing p a c (F ++ E) := by
  have cross (i j : ℕ) (hi : a ≤ i) (hi' : i ≤ b) (hj : b ≤ j) (hj' : j ≤ c)
      (eq : p i = p j) : i = j := by
    obtain ⟨u,v⟩ := l i hi hi'
    obtain ⟨w,z⟩ := r j hj hj'
    rw [eq] at u v
    exact (v (le_antisymm u w)).trans (z (le_antisymm u w)).symm
  refine ⟨?_,?_,?_⟩
  · intro i j hi hi' hj hj' eq
    rcases le_total i b with u|u <;> rcases le_total j b with v|v
    · exact h.1 i j hi u hj v eq
    · exact cross i j hi u v hj' eq
    · exact (cross j i hj v u hi' eq.symm).symm
    · exact g.1 i j u hi' v hj' eq
  · intro e he x hx i hi hi' eq
    subst x
    rcases List.mem_append.mp he with m|m <;> rcases le_total i b with u|u
    · exact (t e m _ hx).not_ge (l i hi u).1
    · exact g.2.1 e m _ hx i u hi' rfl
    · exact h.2.1 e m _ hx i hi u rfl
    · exact (s e m _ hx).not_ge (r i u hi').1
  · intro e he f hf x hx hy
    rcases List.mem_append.mp he with u|u <;> rcases List.mem_append.mp hf with v|v
    · exact g.2.2 e u f v x hx hy
    · exact False.elim ((s f v x hy).not_ge (t e u x hx).le)
    · exact False.elim ((s e u x hx).not_ge (t f v x hy).le)
    · exact h.2.2 e u f v x hx hy

private def Bounds (a b : ℕ) (A D : ℝ) (i : ℕ) (x : Point) : Prop :=
  A ≤ x.1 ∧ x.1 ≤ D ∧ (x.1 = A → i = a) ∧ (x.1 = D → i = b) ∧
  x.2 ≤ x.1-A ∧ x.2 ≤ D-x.1 ∧ x.2 ≤ 1/4

private def Strip (p : ℕ → Point) (a b : ℕ) (A D : ℝ) (E : Edges) : Prop :=
  p a = (A,0) ∧ p b = (D,0) ∧ ClearDrawing p a b E ∧
  (∀ i, a ≤ i → i ≤ b → Bounds a b A D i (p i)) ∧
  (∀ e ∈ E, ∀ x, Inside p e x → A < x.1 ∧ x.1 < D ∧
    x.2 ≤ x.1-A ∧ x.2 ≤ D-x.1 ∧ x.2 ≤ 1/4)

private def Piece (a b : ℕ) (A D : ℝ) (E : Edges) : Prop :=
  a ≤ b ∧ A ≤ D ∧ ∃ f : ℕ → Point, ∀ p : ℕ → Point,
    (∀ i, a ≤ i → i ≤ b → p i = f i) → Strip p a b A D E

private theorem dot_piece (a : ℕ) (A : ℝ) : Piece a a A A [] := by
  refine ⟨le_rfl,le_rfl,fun _ => (A,0),?_⟩
  intro p h
  have e := h a le_rfl le_rfl
  refine ⟨e,e,⟨by intros; omega,by simp,by simp⟩,?_,by simp⟩
  intro i u v
  rw [le_antisymm v u,e]
  norm_num [Bounds]

private theorem join_piece {a b c : ℕ} {A B C : ℝ} {E F : Edges}
    (h : Piece a b A B E) (g : Piece b c B C F) : Piece a c A C (F ++ E) := by
  obtain ⟨ab,AB,f,hf⟩ := h
  obtain ⟨bc,BC,g,hg⟩ := g
  have eq := (hf f (by intros; rfl)).2.1.trans (hg g (by intros; rfl)).1.symm
  refine ⟨ab.trans bc,AB.trans BC,fun i => if i ≤ b then f i else g i,?_⟩
  intro p hp
  obtain ⟨pa,pb,H,L,S⟩ := hf p (fun i u v => (hp i u (v.trans bc)).trans (if_pos v))
  obtain ⟨_,pc,G,R,T⟩ := hg p (by
    intro i u v
    rw [hp i (ab.trans u) v]
    dsimp only
    split
    · rwa [show i = b by omega]
    · rfl)
  refine ⟨pa,pc,join_clear (B := B) H G
    (fun i u v => ⟨(L i u v).2.1,(L i u v).2.2.2.1⟩)
    (fun i u v => ⟨(R i u v).1,(R i u v).2.2.1⟩)
    (fun e m x y => (S e m x y).2.1) (fun e m x y => (T e m x y).1),?_,?_⟩
  · intro i u v
    rcases le_total i b with w|w
    · obtain ⟨l,r,d,k,y,z,t⟩ := L i u w
      refine ⟨l,r.trans BC,d,?_,y,by linarith,t⟩
      intro e
      have ib := k (by linarith)
      exact (R i (by omega) v).2.2.2.1 e
    · obtain ⟨l,r,d,k,y,z,t⟩ := R i w v
      refine ⟨AB.trans l,r,?_,k,by linarith,z,t⟩
      intro e
      have ib := d (by linarith)
      exact (L i u (by omega)).2.2.1 e
  · intro e m x y
    rcases List.mem_append.mp m with m|m
    · obtain ⟨l,r,d,k,t⟩ := T e m x y
      exact ⟨AB.trans_lt l,r,by linarith,k,t⟩
    · obtain ⟨l,r,d,k,t⟩ := S e m x y
      exact ⟨l,r.trans_le BC,d,by linarith,t⟩

private def Supports (p : ℕ → Point) (a b : ℕ) (e : ℕ × ℕ) : Prop :=
  ∃ u v w : ℝ, line u v w (p e.1) = 0 ∧ line u v w (p e.2) = 0 ∧
    ∀ i, a ≤ i → i ≤ b → i ≠ e.1 → i ≠ e.2 → line u v w (p i) < 0

private theorem grid_support {p : ℕ → Point} {a b d j : ℕ} {e : ℕ × ℕ}
    {A σ : ℝ} (hs : σ^2 = 1) (hj : j < d)
    (he : (p e.1 = arc A σ ((j : ℝ)/d) ∧ p e.2 = arc A σ (((j+1 : ℕ) : ℝ)/d)) ∨
          (p e.2 = arc A σ ((j : ℝ)/d) ∧ p e.1 = arc A σ (((j+1 : ℕ) : ℝ)/d)))
    (all : ∀ i, a ≤ i → i ≤ b → i ≠ e.1 → i ≠ e.2 →
      (∃ k : ℕ, k ≠ j ∧ k ≠ j+1 ∧ p i = arc A σ ((k : ℝ)/d)) ∨
      ∃ t, 0 < t ∧ t < 1 ∧ p i = arc A (-σ) t) : Supports p a b e := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let r := (j : ℝ)/d
  let s := ((j+1 : ℕ) : ℝ)/d
  have lt : r < s := (div_lt_div_iff_of_pos_right hd).mpr (by exact_mod_cast Nat.lt_succ_self j)
  have le : s ≤ 1 := (div_le_iff₀ hd).mpr (by rw [one_mul]; exact_mod_cast (show j+1 ≤ d from hj))
  refine ⟨r+s-1,σ,(1-r-s)*A-r*s,?_,?_,?_⟩
  · rcases he with h|h <;> simp [h.1,h.2,secant_value hs,r,s]
  · rcases he with h|h <;> simp [h.1,h.2,secant_value hs,r,s]
  intro i u v f g
  rcases all i u v f g with ⟨k,l,m,h⟩|⟨t,l,m,h⟩
  · rw [h]
    apply secant_strict hs lt
    rcases lt_or_ge k j with h'|h'
    · left; exact (div_lt_div_iff_of_pos_right hd).mpr (by exact_mod_cast h')
    · right; exact (div_lt_div_iff_of_pos_right hd).mpr
        (by exact_mod_cast (show j+1 < k by omega))
  · rw [h]
    exact opposite_strict hs (by unfold r; positivity) lt le l m

private def nextIdx (n h : ℕ) := if h+1 = n then 0 else h+1

private theorem boundary_support {p : ℕ → Point} {a b n m : ℕ} {A : ℝ}
    (hm : 0 < m) (hn : m < n) (g : ℕ → ℕ)
    (pts : ∀ h, h < n → p (g h) = sample A n m h)
    (all : ∀ i, a ≤ i → i ≤ b → ∃ h, h < n ∧ i = g h)
    (h : ℕ) (hh : h < n) : Supports p a b (g h,g (nextIdx n h)) := by
  have low (k : ℕ) (u : m ≤ k) (v : k < n) :
      p (g k) = arc A (-1) (((n-k : ℕ) : ℝ)/(n-m : ℕ)) := by
    rw [pts k v]
    rcases u.eq_or_lt with e|e
    · subst k
      have d : ((n-m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-m ≠ 0 by omega)
      simp [sample_last A n m hm,div_self d,arc]
    · rw [sample,if_neg e.not_ge]
  by_cases u : h < m
  · have e : nextIdx n h = h+1 := if_neg (by omega)
    rw [e]
    apply grid_support (A := A) (σ := 1) (by norm_num) u
    · left
      constructor
      · exact (pts h hh).trans (if_pos u.le)
      · exact (pts (h+1) (by omega)).trans (if_pos (show h+1 ≤ m from u))
    intro i l r f q
    obtain ⟨k,v,rfl⟩ := all i l r
    by_cases w : k ≤ m
    · left
      exact ⟨k,fun t => f (congrArg g t),fun t => q (congrArg g t),
        by rw [pts k v,sample,if_pos w]⟩
    obtain ⟨s,t⟩ := lower_parameter (lt_of_not_ge w) v
    exact Or.inr ⟨_,s,t,low k (by omega) v⟩
  · let j := n-h-1
    have jh : j+1 = n-h := by unfold j; omega
    have jd : j < n-m := by omega
    apply grid_support (A := A) (σ := -1) (by norm_num) jd
    · right
      constructor
      · change p (g (nextIdx n h)) = _
        unfold nextIdx
        split
        · rw [pts 0 (by omega),sample_first,show j = 0 by omega]
          simp [arc]
        · rw [low (h+1) (by omega) (by omega),show n-(h+1) = j by omega]
      · rw [jh] <;> exact low h (by omega) hh
    intro i l r f q
    obtain ⟨k,v,rfl⟩ := all i l r
    change g k ≠ g h at f
    change g k ≠ g (nextIdx n h) at q
    have kh : k ≠ h := fun t => f (congrArg g t)
    have kn : k ≠ nextIdx n h := fun t => q (congrArg g t)
    unfold nextIdx at kn
    by_cases w : m ≤ k
    · left
      exact ⟨n-k,by split_ifs at kn <;> omega,by omega,low k w v⟩
    by_cases z : k = 0
    · subst k
      left
      exact ⟨0,by split_ifs at kn <;> omega,by omega,by rw [pts 0 v,sample_first]; simp [arc]⟩
    have d : (0 : ℝ) < m := by exact_mod_cast hm
    right
    refine ⟨(k : ℝ)/m,div_pos (by positivity) d,(div_lt_iff₀ d).mpr ?_,?_⟩
    · rw [one_mul]; exact_mod_cast (show k < m by omega)
    · rw [pts k v,sample,if_pos (show k ≤ m by omega),neg_neg]

private theorem endpoints_out {x y z : Point} (h : z ∈ openSegment ℝ x y) (ne : x ≠ y) :
    z ≠ x ∧ z ≠ y := by
  obtain ⟨s,t,hs,ht,e,rfl⟩ := h
  constructor
  · intro q
    have h : t • (y-x) = 0 := by
      rw [smul_sub,sub_eq_zero]
      have eq : s • x + t • y = s • x + t • x := by rw [q,← add_smul,e,one_smul]
      exact add_left_cancel eq
    exact ne (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left ht.ne')).symm
  · intro q
    have h : s • (x-y) = 0 := by
      rw [smul_sub,sub_eq_zero]
      have eq : s • x + t • y = s • y + t • y := by rw [q,← add_smul,e,one_smul]
      exact add_right_cancel eq
    exact ne (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hs.ne'))

private def LegalPair (a b : ℕ) (e : ℕ × ℕ) :=
  a ≤ e.1 ∧ e.1 ≤ b ∧ a ≤ e.2 ∧ e.2 ≤ b ∧ e.1 ≠ e.2

private theorem unit_strip {p : ℕ → Point} {a b : ℕ} {A : ℝ} {E : Edges}
    (pa : p a = (A,0)) (pb : p b = (A+1,0))
    (inj : ∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → p i = p j → i = j)
    (bd : ∀ i, a ≤ i → i ≤ b → Bounds a b A (A+1) i (p i))
    (leg : ∀ e ∈ E, LegalPair a b e)
    (inc : ∀ i, a ≤ i → i ≤ b → ∃ j, Supports p a b (i,j))
    (one : ∀ e ∈ E, ∀ f ∈ E, e = f ∨ Supports p a b e ∨ Supports p a b f) :
    Strip p a b A (A+1) E := by
  have side {e f : ℕ × ℕ} (m : e ∈ E) {x} (hx : Inside p e x)
      (s : Supports p a b f) (on : ∀ u v w, line u v w (p f.1) = 0 →
        line u v w (p f.2) = 0 → line u v w x = 0) : e = f ∨ e = f.swap := by
    obtain ⟨u,v,w,l,r,d⟩ := s
    obtain ⟨i,j,k,t,n⟩ := leg e m
    have test (z) (h : a ≤ z) (g : z ≤ b) :
        line u v w (p z) ≤ 0 ∧ (z = f.1 ∨ z = f.2 ∨ line u v w (p z) < 0) := by
      by_cases q : z = f.1
      · exact ⟨by rw [q,l],Or.inl q⟩
      by_cases y : z = f.2
      · exact ⟨by rw [y,r],Or.inr (Or.inl y)⟩
      exact ⟨(d z h g q y).le,Or.inr (Or.inr (d z h g q y))⟩
    obtain ⟨s₁,s₂⟩ := test _ i j
    obtain ⟨t₁,t₂⟩ := test _ k t
    have bad : ¬(line u v w (p e.1) < 0 ∨ line u v w (p e.2) < 0) :=
      fun q => (interior_side s₁ t₁ q hx).ne (on u v w l r)
    rcases s₂ with h|h|h <;> rcases t₂ with g|g|g <;>
      first | exact Or.inl (Prod.ext h g) | exact Or.inr (Prod.ext h g)
            | exact False.elim (n (h.trans g.symm)) | exact False.elim (bad (.inl h))
            | exact False.elim (bad (.inr g))
  refine ⟨pa,pb,⟨inj,?_,?_⟩,bd,?_⟩
  · intro e m x hx i u v eq
    obtain ⟨j,s⟩ := inc i u v
    obtain ⟨l,r,k,t,n⟩ := leg e m
    have out := endpoints_out hx (fun q => n (inj _ _ l r k t q))
    rcases side m hx s (by intros; subst x; assumption) with q|q
    · exact out.1 (by rw [q] <;> exact eq)
    · exact out.2 (by rw [q] <;> exact eq)
  · intro e m f n x hx hy
    have on (g) (h : Inside p g x) (u v w : ℝ)
        (l : line u v w (p g.1) = 0) (r : line u v w (p g.2) = 0) :
        line u v w x = 0 := by
      obtain ⟨s,t,_,_,a',rfl⟩ := h
      rw [line_mix a',l,r]; ring
    rcases one e m f n with q|q|q
    · exact .inl q
    · rcases side n hy q (on e hx) with z|z
      · exact .inl z.symm
      · exact .inr (by rw [z] <;> rfl)
    · exact side m hx q (on f hy)
  · intro e m x hx
    obtain ⟨l,r,k,t,n⟩ := leg e m
    obtain ⟨u,v,d,f,y,z,w⟩ := bd _ l r
    obtain ⟨u',v',d',f',y',z',w'⟩ := bd _ k t
    obtain ⟨s,q,hs,hq,h,rfl⟩ := hx
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    have lo : A < (p e.1).1 ∨ A < (p e.2).1 := by
      by_contra! h'
      exact n ((d (le_antisymm h'.1 u)).trans (d' (le_antisymm h'.2 u')).symm)
    have hi : (p e.1).1 < A+1 ∨ (p e.2).1 < A+1 := by
      by_contra! h'
      exact n ((f (le_antisymm v h'.1)).trans (f' (le_antisymm v' h'.2)).symm)
    refine ⟨?_,?_,?_,?_,?_⟩
    · rcases lo with o|o
      · linear_combination s*o + q*u' - A*h
      · linear_combination s*u + q*o - A*h
    · rcases hi with o|o
      · linear_combination s*o + q*v' + (A+1)*h
      · linear_combination s*v + q*o + (A+1)*h
    · linear_combination s*y + q*y' - A*h
    · linear_combination s*z + q*z' + (A+1)*h
    · linear_combination s*w + q*w' + h/4

private theorem polygon_piece (a n u j : ℕ) (A : ℝ) (E : Edges)
    (hn : 2 ≤ n) (hu : u = 0 ∨ u = n-1) (hj : j < n) (ne : j ≠ u)
    (edges' : ∀ e ∈ E, let g := fun i => a + labels n u j i
      (∃ i, i < n ∧ e = (g i,g ((i+1)%n))) ∨ (2 < n ∧ e = (g 0,g (n-2)))) :
    Piece a (a+n-1) A (A+1) E := by
  let b := a+n-1
  let g := fun i => a + labels n u j i
  let rot := fun i : ℕ => if u = 0 then i else nextIdx n i
  let inv := fun h : ℕ => if u = 0 then h else if h = 0 then n-1 else h-1
  let m := rot j
  have un : u < n := by omega
  have rn (i) (h : i < n) : rot i < n := by unfold rot nextIdx; split_ifs <;> omega
  have ir (i) (h : i < n) : inv (rot i) = i := by
    by_cases h₀ : u = 0
    · simp [inv,rot,h₀]
    by_cases e : i+1 = n
    · simp [inv,rot,nextIdx,h₀,e] <;> omega
    · simp [inv,rot,nextIdx,h₀,e]
  have ri (i) (h : i < n) : inv i < n ∧ rot (inv i) = i := by
    unfold inv rot nextIdx; split_ifs <;> omega
  have ru : rot u = 0 := by unfold rot nextIdx; split_ifs <;> omega
  have mn : m < n := rn j hj
  have mp : 0 < m := by
    by_contra! q
    exact ne (by rw [← ir j hj,← ir u un,ru,show rot j = 0 from Nat.eq_zero_of_le_zero q])
  have gi : Function.Injective g := fun _ _ h =>
    (labels n u j).injective (Nat.add_left_cancel h)
  have gb (i) (h : i < n) : a ≤ g i ∧ g i ≤ b := by
    have := labels_lt un hj h
    unfold g b; omega
  have cover (x) (l : a ≤ x) (r : x ≤ b) : ∃ i, i < n ∧ x = g i := by
    let t := Equiv.swap 0 u
    have h : x-a < n := by unfold b at r; omega
    refine ⟨(labels n u j).symm (x-a),?_,by simp [g,Nat.add_sub_of_le l]⟩
    change t.symm ((Equiv.swap (t j) (n-1)).symm (x-a)) < n
    have sw (x y : ℕ) : (Equiv.swap x y).symm = Equiv.swap x y := by
      ext z
      apply (Equiv.swap x y).injective
      simp
    rw [show t.symm = t from sw 0 u,sw]
    unfold t
    exact swap_lt (by omega) un (swap_lt (swap_lt (by omega) un hj) (by omega) h)
  obtain ⟨gu,gj⟩ := labels_ends (n := n) (by omega) ne
  have ga : g u = a := by simp [g,gu]
  have ge : g j = b := by unfold g b; rw [gj]; omega
  refine ⟨by omega,by linarith,fun x => sample A n m (rot ((labels n u j).symm (x-a))),?_⟩
  intro p hp
  have pts (i) (h : i < n) : p (g i) = sample A n m (rot i) := by
    rw [hp _ (gb i h).1 (gb i h).2]
    simp [g]
  have inj (x y) (l : a ≤ x) (r : x ≤ b) (s : a ≤ y) (t : y ≤ b)
      (q : p x = p y) : x = y := by
    obtain ⟨i,hi,rfl⟩ := cover x l r
    obtain ⟨k,hk,rfl⟩ := cover y s t
    rw [pts i hi,pts k hk] at q
    have eq : (⟨rot i,rn i hi⟩ : Fin n) = ⟨rot k,rn k hk⟩ := sample_injective A mp mn q
    exact congrArg g (by rw [← ir i hi,← ir k hk,show rot i = rot k from congrArg Fin.val eq])
  have pa : p a = (A,0) := by rw [← ga,pts u un,ru,sample_first]
  have pb : p b = (A+1,0) := by rw [← ge,pts j hj]; exact sample_last A n m mp
  have sup (i) (h : i < n) : Supports p a b (g i,g ((i+1)%n)) := by
    have s := boundary_support (A := A) (p := p) (a := a) (b := b) mp mn
      (fun k => g (inv k)) (by
        intro k v
        rw [pts _ (ri k v).1,(ri k v).2]) (by
        intro x l r
        obtain ⟨k,v,rfl⟩ := cover x l r
        exact ⟨rot k,rn k v,by rw [ir k v]⟩) (rot i) (rn i h)
    have eq : (i+1)%n = nextIdx n i := by
      unfold nextIdx
      split
      · rename_i e; rw [e,Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have comm : nextIdx n (rot i) = rot (nextIdx n i) := by
      unfold rot; split <;> rfl
    rw [comm,ir i h,ir (nextIdx n i) (by unfold nextIdx; split <;> omega)] at s
    rwa [eq]
  apply unit_strip pa pb inj
  · intro x l r
    obtain ⟨i,h,rfl⟩ := cover x l r
    have v := rn i h
    have aux (σ t : ℝ) (hs : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) (ht' : t ≤ 1)
        (eq : p (g i) = arc A σ t) : Bounds a b A (A+1) (g i) (p (g i)) := by
      rw [eq]
      simp only [Bounds,arc]
      refine ⟨by linarith,by linarith,?_,?_,?_,?_,?_⟩
      · intro e
        apply inj _ _ l r le_rfl (by unfold b; omega)
        rw [eq,pa,show t = 0 by linarith]; simp [arc]
      · intro e
        apply inj _ _ l r (by unfold b; omega) le_rfl
        rw [eq,pb,show t = 1 by linarith]; simp [arc]
      all_goals rcases hs with rfl|rfl <;> nlinarith [sq_nonneg (t-1/2),sq_nonneg (1-t)]
    by_cases w : rot i ≤ m
    · have d : (0 : ℝ) < m := by exact_mod_cast mp
      exact aux 1 ((rot i : ℝ)/m) (.inl rfl) (by positivity)
        ((div_le_iff₀ d).mpr (by rw [one_mul]; exact_mod_cast w))
        (by rw [pts i h,sample,if_pos w])
    obtain ⟨y,z⟩ := lower_parameter (lt_of_not_ge w) v
    exact aux (-1) _ (.inr rfl) y.le z.le (by rw [pts i h,sample,if_neg w])
  · intro e he
    have pair (i k) (hi : i < n) (hk : k < n) (q : i ≠ k) : LegalPair a b (g i,g k) :=
      ⟨(gb i hi).1,(gb i hi).2,(gb k hk).1,(gb k hk).2,fun h => q (gi h)⟩
    rcases edges' e he with ⟨i,h,rfl⟩|⟨h,rfl⟩
    · apply pair i _ h (Nat.mod_lt _ (by omega))
      by_cases w : i+1 = n
      · rw [w,Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i+1 < n)]; omega
    · exact pair 0 _ (by omega) (by omega) (by omega)
  · intro x l r
    obtain ⟨i,h,rfl⟩ := cover x l r
    exact ⟨_,sup i h⟩
  · intro e he f hf
    rcases edges' e he with ⟨i,h,rfl⟩|⟨_,rfl⟩
    · exact .inr (.inl (sup i h))
    rcases edges' f hf with ⟨i,h,rfl⟩|⟨_,rfl⟩
    · exact .inr (.inr (sup i h))
    · exact .inl rfl

private def DrawableBlock : Block → Prop := fun (p,m,j) =>
  let n := if m = 0 then p else p/3+2
  3 ≤ n ∧ j < n ∧ j ≠ (if m = 2 then n-1 else 0)

private theorem fold_piece (l : List Block) (hl : ∀ x ∈ l, DrawableBlock x)
    (s : ℕ × Edges) (A : ℝ) :
    ∃ E, (l.foldl extend s).2 = E ++ s.2 ∧ Piece s.1 (l.foldl extend s).1 A (A+l.length) E := by
  induction l generalizing s A with
  | nil => exact ⟨[],rfl,by simpa using dot_piece s.1 A⟩
  | cons x l ih =>
    obtain ⟨p,m,j⟩ := x
    let n := if m = 0 then p else p/3+2
    let u := if m = 2 then n-1 else 0
    let g := fun i => s.1 + labels n u j i
    let F := ((List.range n).map fun i => (g i,g ((i+1)%n))) ++
      (if m = 0 then [] else [(g 0,g (n-2))])
    have h : 3 ≤ n ∧ j < n ∧ j ≠ u := hl (p,m,j) (by simp)
    have q := polygon_piece s.1 n u j A F (by omega)
      (by unfold u; split <;> simp) h.2.1 h.2.2 (by
        intro e he
        rcases List.mem_append.mp he with v|v
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp v
          exact .inl ⟨i,List.mem_range.mp hi,rfl⟩
        · split_ifs at v
          · simp at v
          · exact .inr ⟨h.1,List.mem_singleton.mp v⟩)
    have eq : (extend s (p,m,j)).2 = F ++ s.2 := by
      obtain ⟨o,L⟩ := s
      simp only [F,g,u,n,extend,List.append_assoc]
      split_ifs <;> simp
    obtain ⟨E,e,w⟩ := ih (fun y hy => hl y (by simp [hy])) (extend s (p,m,j)) (A+1)
    refine ⟨E ++ F,?_,?_⟩
    · rw [List.foldl_cons,e,eq]
      simp only [F,List.append_assoc]
    · rw [List.foldl_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
        show A + ((l.length : ℝ)+1) = A+1+l.length by ring]
      exact join_piece q w

private def walkEdges (b t : ℕ) : Edges :=
  ((List.range t).map fun i => (b+i,b+i+1)).reverse

private theorem walk_piece (b t : ℕ) (B : ℝ) :
    Piece b (b+t) B (B+t) (walkEdges b t) := by
  induction t with
  | zero => simpa [walkEdges] using dot_piece b B
  | succ t ih =>
    have h : Piece (b+t) (b+t+1) (B+t) (B+t+1) [(b+t,b+t+1)] := by
      have q := polygon_piece (b+t) 2 0 1 (B+t) [(b+t,b+t+1)]
        le_rfl (.inl rfl) (by decide) (by decide) (by
          intro e he
          obtain rfl := List.mem_singleton.mp he
          obtain ⟨l,r⟩ := labels_ends (n := 2) (u := 0) (j := 1) (by decide) (by decide)
          left
          exact ⟨0,by decide,by simp [l,r]⟩)
      exact q
    simpa [walkEdges,List.range_succ,add_assoc] using join_piece ih h

private theorem cap_clear {p : ℕ → Point} {a b : ℕ} {A D : ℝ} {E : Edges}
    (h : Strip p a b A D E) (ab : a ≤ b) (ad : A+1 ≤ D) (top : p (b+1) = roof A D) :
    let F := [(a,b+1),(b,b+1)] ++ E
    ClearDrawing p a (b+1) F ∧
    (∀ i, a ≤ i → i ≤ b+1 → A ≤ (p i).1 ∧ ((p i).1 = A → i = a)) ∧
    ∀ e ∈ F, ∀ x, Inside p e x → A < x.1 := by
  obtain ⟨pa,pb,⟨inj,out,uniq⟩,bd,op⟩ := h
  let R : Edges := [(a,b+1),(b,b+1)]
  have cap (e) (m : e ∈ R) (x) (hx : Inside p e x) :
      A < x.1 ∧ x.1 < (A+D)/2 ∧ x.1-A < x.2 ∧ e = (a,b+1) ∨
      (A+D)/2 < x.1 ∧ x.1 < D ∧ D-x.1 < x.2 ∧ e = (b,b+1) := by
    simp only [R,List.mem_cons,List.not_mem_nil,or_false] at m
    obtain ⟨s,t,hs,ht,q,rfl⟩ := hx
    have u := mul_pos hs (show 0 < D-A by linarith)
    have v := mul_pos ht (show 0 < D-A by linarith)
    have l := congrArg (fun z : ℝ => z*A) q
    have r := congrArg (fun z : ℝ => z*D) q
    rcases m with rfl|rfl
    · left
      simp only [pa,top,roof,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      exact ⟨by linarith,by linarith,by linarith,trivial⟩
    · right
      simp only [pb,top,roof,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      exact ⟨by linarith,by linarith,by linarith,trivial⟩
  have cross (e) (m : e ∈ R) (f) (n : f ∈ E) (x) (hx : Inside p e x)
      (hy : Inside p f x) : False := by
    obtain ⟨_,_,u,v,_⟩ := op f n x hy
    rcases cap e m x hx with ⟨_,_,l,_⟩|⟨_,_,l,_⟩
    · exact l.not_ge u
    · exact l.not_ge v
  have below (i) (u : a ≤ i) (v : i ≤ b) : p i ≠ p (b+1) := by
    have y := (bd i u v).2.2.2.2.2.2
    rw [top]
    intro eq
    rw [eq] at y
    simp only [roof] at y
    linarith
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i j u v w z eq
    rcases v.eq_or_lt with rfl|l <;> rcases z.eq_or_lt with rfl|r
    · rfl
    · exact False.elim (below j w (by omega) eq.symm)
    · exact False.elim (below i u (by omega) eq)
    · exact inj i j u (by omega) w (by omega) eq
  · intro e m x hx i u v eq
    subst x
    rcases List.mem_append.mp m with n|n
    · have c := cap e n _ hx
      rcases v.eq_or_lt with rfl|l
      · rw [top] at c
        simp only [roof] at c
        rcases c with ⟨_,q,_⟩|⟨q,_⟩ <;> exact (lt_irrefl _ q)
      · obtain ⟨_,_,_,_,y,z,_⟩ := bd i u (by omega)
        rcases c with ⟨_,_,q,_⟩|⟨_,_,q,_⟩
        · exact q.not_ge y
        · exact q.not_ge z
    · rcases v.eq_or_lt with rfl|l
      · have y := (op e n _ hx).2.2.2.2
        rw [top] at y
        simp only [roof] at y
        linarith
      · exact out e n _ hx i u (by omega) rfl
  · intro e m f n x hx hy
    rcases List.mem_append.mp m with i|i <;> rcases List.mem_append.mp n with j|j
    · left
      rcases cap e i x hx with ⟨_,l,_,rfl⟩|⟨l,_,_,rfl⟩ <;>
        rcases cap f j x hy with ⟨_,r,_,rfl⟩|⟨r,_,_,rfl⟩ <;> first | rfl | linarith
    · exact False.elim (cross e i f j x hx hy)
    · exact False.elim (cross f j e i x hy hx)
    · exact uniq e i f j x hx hy
  · intro i u v
    rcases v.eq_or_lt with rfl|l
    · rw [top]; simp only [roof]; exact ⟨by linarith,fun h => by exfalso; linarith⟩
    · have q := bd i u (by omega)
      exact ⟨q.1,q.2.2.1⟩
  · intro e m x hx
    rcases List.mem_append.mp m with i|i
    · rcases cap e i x hx with ⟨l,_⟩|⟨l,_⟩ <;> linarith
    · exact (op e i x hx).1

private theorem finish_drawing {z : List ℕ} {l : List Block} {k b : ℕ}
    {p : ℕ → Point} {E : Edges} (h : ClearDrawing p 0 b E)
    (sz : size z l k = b+1) (sub : ∀ e ∈ edges z l k, e ∈ E) :
    IsPlanar (necklaceGraph z l k) := by
  let V := Fin (size z l k)
  let f := fun i : V => p i.val
  have bound (i : V) : i.val ≤ b := by have := i.isLt; omega
  have inj : Function.Injective f := fun i j q =>
    Fin.ext (h.1 _ _ (Nat.zero_le _) (bound i) (Nat.zero_le _) (bound j) q)
  have orient (i j : V) (m : (necklaceGraph z l k).Adj i j)
      (x : Point) (hx : x ∈ openSegment ℝ (f i) (f j)) :
      ∃ e ∈ E, Inside p e x ∧
        ((e.1 = i.val ∧ e.2 = j.val) ∨ (e.1 = j.val ∧ e.2 = i.val)) := by
    change entry (edges z l k) i j = true at m
    simp [entry] at m
    rcases m.2 with u|u
    · exact ⟨_,sub _ u,hx,.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨s,t,v,w,q,rfl⟩ := hx
      exact ⟨_,sub _ u,⟨t,s,w,v,by rw [add_comm,q],add_comm _ _⟩,.inr ⟨rfl,rfl⟩⟩
  refine ⟨f,inj,?_,?_⟩
  · intro i j v m u w hx
    obtain ⟨s,t,hs,ht,q,r⟩ := hx
    have pos : 0 < s := hs.lt_of_ne (by
      intro eq
      subst s
      rw [zero_add] at q
      rw [q,zero_smul,zero_add,one_smul] at r
      exact w (inj r.symm))
    have pos' : 0 < t := ht.lt_of_ne (by
      intro eq
      subst t
      rw [add_zero] at q
      rw [q,zero_smul,add_zero,one_smul] at r
      exact u (inj r.symm))
    obtain ⟨e,he,y,_⟩ := orient i j m (f v) ⟨s,t,pos,pos',q,r⟩
    exact h.2.1 e he _ y v.val (Nat.zero_le _) (bound v) rfl
  · intro i j u v m n ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,he,y,a⟩ := orient i j m x hx
    obtain ⟨g,hg,w,d⟩ := orient u v n x hy
    apply ne
    rw [Sym2.eq_iff]
    rcases h.2.2 e he g hg x y w with rfl|rfl <;>
      (try simp only [Prod.swap] at a d) <;>
      rcases a with ⟨a₁,a₂⟩|⟨a₁,a₂⟩ <;> rcases d with ⟨d₁,d₂⟩|⟨d₁,d₂⟩ <;>
      first | exact .inl ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
            | exact .inr ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

private theorem necklace_planar (z : List ℕ) (l : List Block) (k : ℕ)
    (hk : 3 ≤ k) (hz : validZero z) (hl : valid l) :
    IsPlanar (necklaceGraph z l k) := by
  let Z := z.map (fun p => (p,0,p-1))
  let s := Z.foldl extend (0,[])
  let r := chain z l
  let A : ℝ := z.length
  let B : ℝ := A+l.length
  let b := r.1+(k-2)
  let D : ℝ := B+((k-2 : ℕ) : ℝ)
  have sm : s.1 = mid z := by simpa [s,Z] using prefix_end z hz (0,[])
  have rr : l.foldl extend s = r := by unfold r chain; rw [List.foldl_append] <;> rfl
  obtain ⟨L,hL,left⟩ := fold_piece Z (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have := (hz p hp).1
    simp [DrawableBlock] <;> omega) (0,[]) 0
  change s.2 = L ++ [] at hL
  rw [List.append_nil] at hL
  have pre : Piece 0 s.1 0 A L := by simpa [A,s,Z] using left
  obtain ⟨F,hF,right⟩ := fold_piece l (by
    rintro ⟨p,m,j⟩ h
    have q : 17 ≤ p ∧ p.Prime ∧ p%12 = 5 ∧ m ≤ 2 ∧ (m = 2 ∨ 1 ≤ j) ∧
        (if m = 0 then 2*j ≤ p else j ≤ p/3) := hl (p,m,j) h
    simp only [DrawableBlock]
    split_ifs at q ⊢ <;> omega) s A
  rw [rr] at hF right
  rw [hL] at hF
  have main : Piece s.1 b A D (walkEdges r.1 (k-2) ++ F) :=
    join_piece right (walk_piece r.1 (k-2) B)
  obtain ⟨_,_,f,hf⟩ := pre
  obtain ⟨ab,_,g,hg⟩ := main
  have eq := (hf f (by intros; rfl)).2.1.trans (hg g (by intros; rfl)).1.symm
  let p := fun i => if i ≤ s.1 then f i else if i ≤ b then g i else roof A D
  obtain ⟨_,_,H,U,W⟩ := hf p (fun i _ v => if_pos v)
  have midstrip := hg p (by
    intro i u v
    unfold p
    rw [if_pos v]
    split
    · rwa [show i = s.1 by omega]
    · rfl)
  have ad : A+1 ≤ D := by
    have q : (1 : ℝ) ≤ ((k-2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k-2 by omega)
    unfold D B
    linarith [Nat.cast_nonneg (α := ℝ) l.length]
  obtain ⟨G,V,T⟩ := cap_clear midstrip ab ad (by
    unfold p
    rw [if_neg (show ¬b+1 ≤ s.1 by omega),if_neg (show ¬b+1 ≤ b by omega)])
  have result := join_clear H G (B := A)
    (fun i u v => ⟨(U i u v).2.1,(U i u v).2.2.2.1⟩) V
    (fun e m x y => (W e m x y).2.1) T
  have sz : size z l k = b+1+1 := by change r.1+k = _; unfold b; omega
  apply finish_drawing result sz
  intro e he
  change e ∈ (mid z,size z l k-1) ::
    (((List.range (k-1)).map fun i => (r.1+i,r.1+i+1)) ++ r.2) at he
  rw [sz,← sm,hF,show k-1 = (k-2)+1 by omega,List.range_succ] at he
  simp [walkEdges,b] at he ⊢
  rcases he with h|h|h|h|h
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

private abbrev st_C := ℕ → Bool

private def st_ok (E : Edges) (c : st_C) := ∀ e ∈ E, c e.1 = c e.2
private def st_all (o : ℕ) (c : st_C) := ∀ i ≤ o, c i = c 0
private noncomputable def st_hit (d : ℤ) (P : Prop) : ℕ := by
  classical
  exact if d = 0 ∧ P then 1 else 0

private def st_sum (E : Edges) (f : Edges → ℕ) := (E.sublists.map f).sum

private lemma st_congr {E : Edges} {f g : Edges → ℕ}
    (h : ∀ S, S ⊆ E → f S = g S) : st_sum E f = st_sum E g := by
  unfold st_sum
  rw [List.map_congr_left (fun _ hs => h _ (List.mem_sublists.mp hs).subset)]

private lemma st_app (E F : Edges) (f : Edges → ℕ) :
    st_sum (E ++ F) f = st_sum F (fun T => st_sum E (fun S => f (S ++ T))) := by
  unfold st_sum
  rw [List.sublists_append,List.bind_eq_flatMap]
  induction F.sublists with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
    simp [Function.comp_def]

private lemma st_cons (e : ℕ × ℕ) (E : Edges) (f : Edges → ℕ) :
    st_sum (e :: E) f = st_sum E f + st_sum E (fun S => f (e :: S)) := by
  unfold st_sum
  rw [((List.sublists_cons_perm_append e E).map f).sum_eq]
  simp [Function.comp_def]

private lemma st_lin (E : Edges) (f g : Edges → ℕ) (a b : ℕ) :
    st_sum E (fun S => a * f S + b * g S) = a * st_sum E f + b * st_sum E g := by
  unfold st_sum
  induction E.sublists with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma st_ok_app (E F : Edges) (c : st_C) :
    st_ok (E ++ F) c ↔ st_ok E c ∧ st_ok F c := by
  simp [st_ok, or_imp, forall_and]

private def st_path (g : ℕ → ℕ) (n : ℕ) : Edges :=
  (List.range n).map fun i => (g i,g (i+1))

private def st_int (g : ℕ → ℕ) (n : ℕ) (c : st_C) :=
  ∀ i, 0 < i → i < n → c (g i) = c 0

private def st_free (P : st_C → Prop) (x : ℕ) :=
  ∀ (c : st_C) (b : Bool), P (Function.update c x b) ↔ P c

-- A selected arc transmits equality. With one omission only the endpoints matter.
set_option maxHeartbeats 1000000 in
private lemma st_arc (g : ℕ → ℕ) (n : ℕ) (d : ℤ) (P R : st_C → Prop)
    (hi : ∀ i ≤ n, ∀ j ≤ n, g i = g j → i = j)
    (hf : ∀ i, 0 < i → i < n → g i ≠ 0 ∧ st_free P (g i) ∧ st_free R (g i))
    (hp : P (fun _ => false))
    (hr : ∀ c, R c → c (g 0) = c 0 ∧ c (g n) = c 0) :
    st_sum (st_path g n) (fun S => st_hit (d + S.length)
      (∀ c, P c → st_ok S c → R c ∧ st_int g n c)) =
    st_hit (d + n) (∀ c, P c → c (g 0) = c (g n) → R c) +
      n * st_hit (d + n - 1) (∀ c, P c → R c) := by
  induction n generalizing d P R with
  | zero => simp [st_path, st_sum, st_ok, st_int]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have h (c : st_C) : st_int g 1 c := by intro i a b; omega
      rw [show st_path g 1 = [(g 0,g 1)] by simp [st_path,List.range_succ],st_cons]
      simp [st_sum,st_ok,h,add_comm]
    let x := g n
    let a := g 0
    let b := g (n+1)
    obtain ⟨hx,hP,hR⟩ := hf n (by omega) (by omega)
    have ha : a ≠ x := fun h => hn (hi 0 (by omega) n (by omega) h).symm
    have hb : b ≠ x := fun h => Nat.succ_ne_self n (hi _ le_rfl n (by omega) h)
    have splitR (c : st_C) : R c ∧ st_int g (n+1) c ↔
        (R c ∧ c x = c 0) ∧ st_int g n c := by
      unfold st_int
      dsimp [x]
      constructor
      · exact fun h => ⟨⟨h.1,h.2 n (by omega) (by omega)⟩,fun i u v => h.2 i u (by omega)⟩
      · rintro ⟨⟨r,e⟩,t⟩
        exact ⟨r,fun i u v => if h : i = n then h.symm ▸ e else t i u (by omega)⟩
    have step (q : Bool) (t : ℤ) := ih t (fun c => P c ∧ (q = true → c x = c b))
      (fun c => R c ∧ c x = c 0)
      (fun i u j v => hi i (by omega) j (by omega))
      (by
        intro i u v
        obtain ⟨h,h₁,h₂⟩ := hf i u (by omega)
        have e : x ≠ g i := fun f => by have := hi n (by omega) i (by omega) f; omega
        have f : b ≠ g i := fun f => by have := hi (n+1) le_rfl i (by omega) f; omega
        exact ⟨h,fun c y => by simp [h₁ c y,Function.update_of_ne e,Function.update_of_ne f],
          fun c y => by simp [h₂ c y,Function.update_of_ne e,Function.update_of_ne h.symm]⟩)
      ⟨hp,fun _ => rfl⟩ (fun c h => ⟨(hr c h.1).1,h.2⟩)
    have leaf (y : ℕ) (hy : y ≠ x) (ey : ∀ c, R c → c y = c 0) :
        (∀ c, P c → c x = c y → R c ∧ c x = c 0) ↔ ∀ c, P c → R c := by
      constructor
      · intro H c p
        exact (hR c (c y)).mp (H (Function.update c x (c y)) ((hP c (c y)).mpr p)
          (by simp [Function.update_of_ne hy])).1
      · exact fun H c p e => ⟨H c p,e.trans (ey c (H c p))⟩
    have both : (∀ c, P c → c x = c b → c a = c x → R c ∧ c x = c 0) ↔
        ∀ c, P c → c a = c b → R c := by
      constructor
      · intro H c p e
        exact (hR c (c b)).mp (H (Function.update c x (c b)) ((hP c (c b)).mpr p)
          (by simp [Function.update_of_ne hb]) (by simp [Function.update_of_ne ha,e])).1
      · intro H c p e f
        have r := H c p (f.trans e)
        exact ⟨r,e.trans (hr c r).2⟩
    have bad : ¬ ∀ c, P c → R c ∧ c x = c 0 := by
      intro H
      have h := (H _ ((hP (fun _ => false) true).mpr hp)).2
      simp [x,Function.update_of_ne hx.symm] at h
    have none (t : ℤ) : st_hit t (∀ c, P c → R c ∧ c x = c 0) = 0 := by
      simp [st_hit,bad]
    have e₀ := step false d
    have e₁ := step true (d+1)
    simp only [Bool.false_eq_true, false_implies, and_true, true_implies, and_imp,
      none, mul_zero, add_zero] at e₀ e₁
    rw [show st_path g (n+1) = st_path g n ++ [(x,b)] by
      simp [st_path,List.range_succ,x,b],st_app,st_cons]
    have nil (f : Edges → ℕ) : st_sum [] f = f [] := by simp [st_sum]
    rw [nil,nil]
    simp only [List.append_nil, List.length_append, List.length_cons, List.length_nil,
      st_ok_app, show ∀ c, st_ok [(x,b)] c ↔ c x = c b by simp [st_ok], splitR,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, and_imp]
    have swap (S : Edges) :
        (∀ c, P c → st_ok S c → c x = c b → (R c ∧ c x = c 0) ∧ st_int g n c) ↔
        (∀ c, P c → c x = c b → st_ok S c → (R c ∧ c x = c 0) ∧ st_int g n c) := by grind
    simp only [swap, show ∀ t : ℤ, d + (t + 1) = d + 1 + t by intros; ring, e₀, e₁]
    change st_hit _ (∀ c, P c → c a = c x → R c ∧ c x = c 0) +
      (st_hit _ (∀ c, P c → c x = c b → c a = c x → R c ∧ c x = c 0) +
      n * st_hit _ (∀ c, P c → c x = c b → R c ∧ c x = c 0)) = _
    have la : (∀ c, P c → c a = c x → R c ∧ c x = c 0) ↔ ∀ c, P c → R c :=
      ⟨fun h => (leaf a ha (fun c h => (hr c h).1)).mp (fun c p e => h c p e.symm),
       fun h c p e => (leaf a ha (fun c h => (hr c h).1)).mpr h c p e.symm⟩
    simp only [la, both, leaf b hb (fun c h => (hr c h).2)]
    simp only [a, b, show d + 1 + (n : ℤ) - 1 = d + n by ring]
    ring

private def st_fix (g : ℕ → ℕ) (L j o : ℕ) (c : st_C) :=
  st_all o c ∧ c (g 0) = c 0 ∧ c (g j) = c 0 ∧ c (g L) = c 0 ∧ c (g (L+1)) = c 0

private abbrev st_link (a : Bool) (x y : Bool) := a = true → x = y

set_option maxHeartbeats 1000000 in
private lemma st_two (g : ℕ → ℕ) (L j o : ℕ) (d : ℤ) (P : st_C → Prop)
    (hj : j ≤ L) (hi : Function.Injective g)
    (hb : ∀ i, 0 < i → i < L → i ≠ j → o < g i)
    (hf : ∀ i, 0 < i → i < L → i ≠ j → st_free P (g i))
    (hp : P (fun _ => false)) :
    let V := fun a b t => st_hit (d + L - t)
      (∀ c, P c → st_link a (c (g 0)) (c (g j)) →
        st_link b (c (g j)) (c (g L)) → st_fix g L j o c)
    st_sum (st_path g L) (fun S => st_hit (d + S.length)
      (∀ c, P c → st_ok S c → st_fix g L j o c ∧ st_int g L c)) =
    V true true 0 + (L-j) * V true false 1 +
      j * (V false true 1 + (L-j) * V false false 2) := by
  let h := fun i => g (j+i)
  let R := st_fix g L j o
  have he : h (L-j) = g L := by simp [h,Nat.add_sub_of_le hj]
  have hn : h 0 = g j := by simp [h]
  have fr (i : ℕ) (a : 0 < i) (b : i < L) (e : i ≠ j) : st_free R (g i) := by
    have u := hb i a b e
    intro c y
    have eq (v : ℕ) (hv : v ≤ o) : Function.update c (g i) y v = c v :=
      Function.update_of_ne (by omega) _ _
    simp only [R,st_fix,st_all,eq 0 (by omega),Function.update_of_ne
      (show g 0 ≠ g i from hi.ne (by omega)),Function.update_of_ne (hi.ne e.symm),
      Function.update_of_ne (show g L ≠ g i from hi.ne (by omega)),
      Function.update_of_ne (show g (L+1) ≠ g i from hi.ne (by omega))]
    simp [Function.update_apply] <;> grind
  have first (T : Edges) (ht : T ⊆ st_path h (L-j)) :=
    st_arc g j (d + T.length) (fun c => P c ∧ st_ok T c)
      (fun c => R c ∧ st_int h (L-j) c)
      (fun _ _ _ _ h => hi h)
      (by
        intro i a b
        have u := hb i a (by omega) (by omega)
        refine ⟨by omega,?_,?_⟩
        · intro c y
          have eq : st_ok T (Function.update c (g i) y) ↔ st_ok T c := by
            apply forall_congr'
            intro e
            apply forall_congr'
            intro he'
            obtain ⟨v,_,rfl⟩ := List.mem_map.mp (ht he')
            simp [h,Function.update_of_ne (show g (j+v) ≠ g i from hi.ne (by omega)),
              Function.update_of_ne (show g (j+(v+1)) ≠ g i from hi.ne (by omega))]
          dsimp only
          rw [eq,hf i a (by omega) (by omega) c y]
        · intro c y
          have eq (v : ℕ) : h v ≠ g i := hi.ne (by omega : j+v ≠ i)
          simp only [fr i a (by omega) (by omega) c y,st_int,Function.update_of_ne (eq _),
            Function.update_of_ne (show 0 ≠ g i by omega)])
      ⟨hp,fun _ _ => rfl⟩ (fun _ r => ⟨r.1.2.1,r.1.2.2.1⟩)
  let F := fun (a : Bool) (t : ℤ) (T : Edges) => st_hit (d + j - t + T.length)
    (∀ c, (P c ∧ st_link a (c (g 0)) (c (g j))) → st_ok T c → R c ∧ st_int h (L-j) c)
  have second (a : Bool) (t : ℤ) := st_arc h (L-j) (d + j - t)
    (fun c => P c ∧ st_link a (c (g 0)) (c (g j))) R
    (fun i _ v _ e => Nat.add_left_cancel (hi e : j+i = j+v))
    (by
      intro i u v
      have w := hb (j+i) (by omega) (by omega) (by omega)
      refine ⟨by dsimp [h]; omega,?_,fr _ (by omega) (by omega) (by omega)⟩
      intro c y
      simp only [h,hf (j+i) (by omega) (by omega) (by omega) c y,
        Function.update_of_ne (show g 0 ≠ g (j+i) from hi.ne (by omega)),
        Function.update_of_ne (show g j ≠ g (j+i) from hi.ne (by omega))])
    ⟨hp,fun _ => rfl⟩ (by intro c r; rw [he,hn]; exact ⟨r.2.2.1,r.2.2.2.1⟩)
  have decomp : st_path g L = st_path g j ++ st_path h (L-j) := by
    unfold st_path
    conv => lhs; rw [← Nat.add_sub_of_le hj,List.range_add]
    simp [h,Function.comp_def,add_assoc]
  dsimp only
  rw [decomp,st_app]
  have e : ∀ c, st_fix g L j o c ∧ st_int g L c ↔
      (R c ∧ st_int h (L-j) c) ∧ st_int g j c := by
    intro c
    constructor
    · exact fun r => ⟨⟨r.1,fun i a b => r.2 (j+i) (by omega) (by omega)⟩,
        fun i a b => r.2 i a (by omega)⟩
    · rintro ⟨⟨r,u⟩,v⟩
      refine ⟨r,fun i a b => ?_⟩
      rcases lt_trichotomy i j with l|l|l
      · exact v i a l
      · rw [l]; exact r.2.2.1
      · simpa [h,Nat.add_sub_of_le l.le] using u (i-j) (by omega) (by omega)
  trans st_sum (st_path h (L-j)) (fun T => 1 * F true 0 T + j * F false 1 T)
  · apply st_congr
    intro T ht
    refine Eq.trans ?_ ((first T ht).trans ?_)
    · apply st_congr
      intro S _
      rw [List.length_append,Nat.cast_add]
      congr 1
      · ring
      · apply propext; simp only [e,st_ok_app,and_imp]; grind
    · simp only [F,one_mul,st_link,true_implies,Bool.false_eq_true,false_implies,
        and_true,and_imp]
      apply congrArg₂ Nat.add
      · congr 1
        · ring
        · exact propext ⟨fun h c p x y => h c p y x,fun h c p x y => h c p y x⟩
      · apply congrArg (j * ·)
        congr 1 <;> ring
  · rw [st_lin,one_mul]
    unfold F
    rw [second,second]
    simp only [he,hn,st_link,true_implies,Bool.false_eq_true,false_implies,and_true,and_imp,
      R,Nat.cast_sub hj]
    ring_nf

private abbrev st_rule (w p a b f r s : Bool) (x y z A B C D : Bool) :=
  (if w then D else A) = x ∧ st_link p B y ∧ st_link a A B ∧ st_link b B C ∧
    st_link f A C ∧ st_link r C D ∧ st_link s D A

private def st_every (q : Bool → Bool) := q false && q true

private lemma st_every_iff (q : Bool → Bool) :
    st_every q = true ↔ ∀ i, q i = true := by
  simp [st_every,Bool.forall_bool,and_comm]

private def st_check (w p a b f r s x y A B C D : Bool) : Bool :=
  ((if w then D else A) == x) && (!p || B == y) && (!a || A == B) &&
    (!b || B == C) && (!f || A == C) && (!r || C == D) && (!s || D == A)

private lemma st_check_iff (w p a b f r s x y A B C D : Bool) :
    st_check w p a b f r s x y A B C D = true ↔
      st_rule w p a b f r s x y false A B C D := by
  have link (i v t : Bool) : (!i || v == t) = true ↔ st_link i v t := by
    cases i <;> simp [st_link]
  simp only [st_check,Bool.and_eq_true,link,beq_iff_eq,st_rule,and_assoc]

-- Check the two possible relative colors of the prefix endpoints.
private def st_kind (w p a b f r s : Bool) : ℕ :=
  let q := st_check w p a b f r s false
  if st_every fun A => st_every fun B => st_every fun C => st_every fun D =>
      !(q false A B C D) || (!A && !B && !C && !D) then
    if st_every fun A => st_every fun B => st_every fun C => st_every fun D =>
        !(q true A B C D) then 2 else 1
  else 0

private lemma st_flip (w p a b f r s x y z A B C D : Bool) :
    st_rule w p a b f r s (!x) (!y) z (!A) (!B) (!C) (!D) ↔
      st_rule w p a b f r s x y z A B C D := by
  cases w <;> simp [st_rule,st_link]

private lemma st_table (w p a b f r s x y z : Bool) (U : Prop)
    (guard : st_kind w p a b f r s ≠ 0 ∨ x = y) (same : U → x = y) :
    (∀ A B C D, st_rule w p a b f r s x y z A B C D →
      U ∧ A = z ∧ B = z ∧ C = z ∧ D = z) ↔
    ((st_kind w p a b f r s = 2 → x = y) →
      st_kind w p a b f r s ≠ 0 ∧ U ∧ x = z) := by
  let Q := st_rule w p a b f r s
  let M := ∀ A B C D, Q false false false A B C D →
    A = false ∧ B = false ∧ C = false ∧ D = false
  let N := ∀ A B C D, ¬ Q false true false A B C D
  let q := st_check w p a b f r s false
  let m := st_every fun A => st_every fun B => st_every fun C => st_every fun D =>
    !(q false A B C D) || (!A && !B && !C && !D)
  let n := st_every fun A => st_every fun B => st_every fun C => st_every fun D =>
    !(q true A B C D)
  have hm : m = true ↔ M := by
    have imp (i t : Bool) : (!i || t) = true ↔ (i = true → t = true) := by
      cases i <;> simp
    simp only [m,q,st_every_iff,imp,st_check_iff,Bool.and_eq_true,
      Bool.not_eq_true_eq_eq_false,and_assoc,M,Q]
  have hn : n = true ↔ N := by
    have neg (i : Bool) : (!i) = true ↔ ¬ i = true := by cases i <;> decide
    simp only [n,q,st_every_iff,neg,st_check_iff,N,Q]
  have kind : st_kind w p a b f r s = (if m then if n then 2 else 1 else 0) := rfl
  have tags (i j : Bool) :
      let t : ℕ := if i then if j then 2 else 1 else 0
      (t ≠ 0 ↔ i = true) ∧ (t = 2 ↔ i = true ∧ j = true) := by
    cases i <;> cases j <;> decide
  have mono : st_kind w p a b f r s ≠ 0 ↔ M := by
    rw [kind]
    exact (tags m n).1.trans hm
  have mixed : st_kind w p a b f r s = 2 ↔ M ∧ N := by
    rw [kind]
    exact (tags m n).2.trans (and_congr hm hn)
  by_cases e : x = y
  · subst y
    have uniform : (∀ A B C D, Q x x z A B C D →
        A = x ∧ B = x ∧ C = x ∧ D = x) ↔ M := by
      cases x
      · exact Iff.rfl
      · constructor
        · intro h A B C D t
          simpa using h (!A) (!B) (!C) (!D) ((st_flip w p a b f r s false false z A B C D).mpr t)
        · intro h A B C D t
          simpa using h (!A) (!B) (!C) (!D) ((st_flip w p a b f r s true true false A B C D).mpr t)
    constructor
    · intro h _
      have v := h x x x x (by simp [st_rule,st_link])
      refine ⟨mono.mpr (uniform.mp ?_),v.1,v.2.1⟩
      intro A B C D t
      simpa only [← v.2.1] using (h A B C D t).2
    · intro h A B C D t
      obtain ⟨k,u,rfl⟩ := h (fun _ => rfl)
      exact ⟨u,uniform.mpr (mono.mp k) _ _ _ _ t⟩
  · have k := guard.resolve_right e
    have empty : (∀ A B C D, ¬ Q x y z A B C D) ↔ N := by
      cases x <;> cases y
      · exact (e rfl).elim
      · exact Iff.rfl
      · constructor
        · intro h A B C D t
          exact h (!A) (!B) (!C) (!D) ((st_flip w p a b f r s false true z A B C D).mpr t)
        · intro h A B C D t
          exact h (!A) (!B) (!C) (!D) ((st_flip w p a b f r s true false false A B C D).mpr t)
      · exact (e rfl).elim
    constructor
    · intro h t
      have n := empty.mp (fun A B C D q => e (same (h A B C D q).1))
      exact (e (t (mixed.mpr ⟨mono.mp k,n⟩))).elim
    · intro h A B C D q
      by_cases t : st_kind w p a b f r s = 2
      · exact (empty.mpr (mixed.mp t).2 A B C D q).elim
      · exact (e (same (h (fun v => (t v).elim)).2.1)).elim

private def st_side (g : ℕ → ℕ) (L : ℕ) (f r s : Bool) (c : st_C) :=
  st_link f (c (g 0)) (c (g L)) ∧ st_link r (c (g L)) (c (g (L+1))) ∧
    st_link s (c (g (L+1))) (c (g 0))

private def st_bound (E : Edges) (o : ℕ) := ∀ e ∈ E, e.1 ≤ o ∧ e.2 ≤ o

private lemma st_project (g : ℕ → ℕ) (L j o u : ℕ) (S : Edges)
    (w p a b f r s : Bool) (hu : u ≤ o) (hs : st_bound S o)
    (hi : Function.Injective g) (hj : j ≤ L)
    (ho : g (if w then L+1 else 0) = o)
    (hb : ∀ i ≤ L+1, o ≤ g i)
    (ha : j = 0 → a = true) (hc : j = L → b = true) :
    (∀ c, (st_ok S c ∧ st_link p (c (g j)) (c u) ∧ st_side g L f r s c) →
      st_link a (c (g 0)) (c (g j)) → st_link b (c (g j)) (c (g L)) →
        st_fix g L j o c) ↔
    st_kind w p a b f r s ≠ 0 ∧
      ∀ c, st_ok S c → (st_kind w p a b f r s = 2 → c o = c u) → st_all o c := by
  let K := st_kind w p a b f r s
  constructor
  · intro H
    have main (c : st_C) (h : st_ok S c) (guard : K ≠ 0 ∨ c o = c u) :
        (K = 2 → c o = c u) → K ≠ 0 ∧ st_all o c ∧ c o = c 0 := by
      apply (st_table w p a b f r s (c o) (c u) (c 0) (st_all o c) guard
        (fun h => (h o le_rfl).trans (h u hu).symm)).mp
      intro A B C D q
      obtain ⟨qw,qp,qa,qb,qf,qr,qs⟩ := q
      let d := fun i => if i ≤ o then c i else if i = g 0 then A else
        if i = g j then B else if i = g L then C else D
      have old (i : ℕ) (e : i ≤ o) : d i = c i := if_pos e
      have le (i : ℕ) (e : i ≤ L+1) : g i ≤ o ↔ i = (if w then L+1 else 0) :=
        ⟨fun t => hi ((le_antisymm t (hb i e)).trans ho.symm),fun t => by rw [t,ho]⟩
      have vals : d (g 0) = A ∧ d (g j) = B ∧ d (g L) = C ∧ d (g (L+1)) = D := by
        unfold st_link at qa qb
        have j0 : j = 0 → A = B := fun h => qa (ha h)
        have jL : j = L → B = C := fun h => qb (hc h)
        have zero : w = false → c (g 0) = A := by
          intro e
          rw [e] at ho qw
          exact (congrArg c ho).trans qw.symm
        have last : w = true → c (g (L+1)) = D := by
          intro e
          rw [e] at ho qw
          exact (congrArg c ho).trans qw.symm
        have v0 : d (g 0) = A := by
          by_cases h : g 0 ≤ o
          · rw [old _ h]
            have t := (le 0 (by omega)).mp h
            apply zero
            by_contra e
            have hw : w = true := Bool.eq_true_of_not_eq_false e
            rw [if_pos hw] at t
            omega
          · simp [d,h]
        have vj : d (g j) = B := by
          by_cases e : j = 0
          · exact (congrArg (fun i => d (g i)) e).trans (v0.trans (j0 e))
          have n : g j ≠ g 0 := hi.ne e
          have t : ¬ g j ≤ o := fun h => by
            have := (le j (by omega)).mp h
            split at this <;> omega
          simp [d,t,n]
        have vL : d (g L) = C := by
          by_cases e : j = L
          · exact (congrArg (fun i => d (g i)) e.symm).trans (vj.trans (jL e))
          have t : ¬ g L ≤ o := fun h => by
            have := (le L (by omega)).mp h
            split at this <;> omega
          simp [d,t,hi.eq_iff,Ne.symm e,show L ≠ 0 by omega]
        refine ⟨v0,vj,vL,?_⟩
        by_cases h : g (L+1) ≤ o
        · rw [old _ h]
          have := (le _ le_rfl).mp h
          apply last
          by_contra e
          rw [if_neg e] at this
          omega
        · simp [d,h,hi.eq_iff,show L+1 ≠ j by omega]
      have ok : st_ok S d := by
        intro e he
        rw [old _ (hs e he).1,old _ (hs e he).2,h e he]
      have v := H d ⟨ok,by rwa [vals.2.1,old u hu],by
        unfold st_side; rw [vals.1,vals.2.2.1,vals.2.2.2]; exact ⟨qf,qr,qs⟩⟩
        (by rwa [vals.1,vals.2.1]) (by rwa [vals.2.1,vals.2.2.1])
      refine ⟨fun i e => by simpa only [old i e,old 0 (by omega)] using v.1 i e,?_⟩
      simpa only [vals.1,vals.2.1,vals.2.2.1,vals.2.2.2,old 0 (by omega)] using v.2
    have k := (main (fun _ => false) (fun _ _ => rfl) (Or.inr rfl) (fun _ => rfl)).1
    exact ⟨k,fun c h t => (main c h (Or.inl k) t).2.1⟩
  · rintro ⟨k,H⟩ c ⟨ok,hp,hf,hr,hs'⟩ h₁ h₂
    have t := (st_table w p a b f r s (c o) (c u) (c 0) (st_all o c) (Or.inl k)
      (fun h => (h o le_rfl).trans (h u hu).symm)).mpr
      (fun e => ⟨k,H c ok e,H c ok e o le_rfl⟩)
    have anchor : (if w then c (g (L+1)) else c (g 0)) = c o := by
      cases w <;> exact congrArg c ho
    exact t (c (g 0)) (c (g j)) (c (g L)) (c (g (L+1))) ⟨anchor,
      hp,h₁,h₂,hf,hr,hs'⟩

private noncomputable def st_count (E : Edges) (o u : ℕ) (p : Bool) (d : ℤ) :=
  st_sum E fun S => st_hit (d + p.toNat + S.length - o)
    (∀ c, st_ok S c → st_link p (c o) (c u) → st_all o c)

-- A positive surplus would require fewer edges than connectivity permits.
private def st_state (E : Edges) (o u T F : ℕ) :=
  ∀ p d, 0 ≤ d → st_count E o u p d = if d = 0 then (if p then F else T) else 0

private noncomputable def st_val (E : Edges) (o u : ℕ) (k : ℕ) (d : ℤ) :=
  if k = 0 then 0 else if k = 2 then st_count E o u true (d-1) else st_count E o u false d

private def st_piece (L j : ℕ) (w p f r s : Bool) (V : ℕ → ℤ → ℕ) :=
  let t : ℤ := (p.toNat : ℤ) + f.toNat + r.toNat + s.toNat - 1
  let B := fun a b i => V (st_kind w p a b f r s) (t-i)
  B true true 0 + (L-j) * B true false 1 + j * (B false true 1 + (L-j) * B false false 2)

private lemma st_piece_eq (g : ℕ → ℕ) (L j o u : ℕ) (E : Edges) (w p f r s : Bool)
    (d : ℤ) (hu : u ≤ o) (hs : st_bound E o)
    (hi : Function.Injective g) (hj : j ≤ L)
    (ho : g (if w then L+1 else 0) = o)
    (hb : ∀ i ≤ L+1, o ≤ g i) :
    st_sum E (fun S => st_sum (st_path g L) fun T =>
      st_hit (d + p.toNat + f.toNat + r.toNat + s.toNat + S.length - (o+L+1 : ℕ) + T.length)
        (∀ c, (st_ok S c ∧ st_link p (c (g j)) (c u) ∧ st_side g L f r s c) →
          st_ok T c → st_fix g L j o c ∧ st_int g L c)) =
      st_piece L j w p f r s (fun k t => st_val E o u k (d+t)) := by
  let t : ℤ := (p.toNat : ℤ) + f.toNat + r.toNat + s.toNat - 1
  let B := fun (a b : Bool) (i : ℤ) (S : Edges) =>
    let k := st_kind w p a b f r s
    st_hit (d + (t-i) + S.length - o)
      (k ≠ 0 ∧ ∀ c, st_ok S c → (k = 2 → c o = c u) → st_all o c)
  have ev (a b : Bool) (i : ℤ) : st_sum E (B a b i) =
      st_val E o u (st_kind w p a b f r s) (d+(t-i)) := by
    unfold st_val
    split_ifs with e h
    · simp [B,e,st_hit,st_sum]
    · simp [B,h,st_count,st_link,Bool.toNat]
    · simp [B,e,h,st_count,st_link,Bool.toNat]
  trans st_sum E (fun S => 1 * (1 * B true true 0 S + (L-j) * B true false 1 S) +
      j * (1 * B false true 1 S + (L-j) * B false false 2 S))
  · apply st_congr
    intro S hS
    have bd : st_bound S o := fun e he => hs e (hS he)
    have strict (i : ℕ) (a : 0 < i) (b : i < L) : o < g i := by
      apply lt_of_le_of_ne (hb i (by omega))
      intro e
      have := hi (ho.trans e)
      split at this <;> omega
    rw [st_two g L j o _ _ hj hi (fun i a b _ => strict i a b) (by
      intro i a b e c y
      have z := strict i a b
      have old (v : ℕ) (h : v ≤ o) : Function.update c (g i) y v = c v :=
        Function.update_of_ne (by omega) _ _
      have ok : st_ok S (Function.update c (g i) y) ↔ st_ok S c := by
        apply forall_congr'; intro v; apply forall_congr'; intro h
        rw [old _ (bd v h).1,old _ (bd v h).2]
      simp only [ok,old u hu,st_side,Function.update_of_ne (hi.ne e.symm),
        Function.update_of_ne (show g 0 ≠ g i from hi.ne (by omega)),
        Function.update_of_ne (show g L ≠ g i from hi.ne (by omega)),
        Function.update_of_ne (show g (L+1) ≠ g i from hi.ne (by omega))])
      (by simp [st_ok,st_link,st_side])]
    dsimp only [B,t]
    have pr (a b : Bool) := st_project g L j o u S w p a b f r s hu bd hi hj ho hb
    by_cases x : j = 0 <;> by_cases y : j = L
    · simp only [pr true true (fun _ => rfl) (fun _ => rfl),one_mul,
        show L-j = 0 by omega,zero_mul,add_zero]
      simp only [show ∀ v : ℕ, j*v = 0 by simp [x]]
      simp only [add_zero]; push_cast; ring_nf
    · simp only [pr true true (fun _ => rfl) (fun _ => rfl),
        pr true false (fun _ => rfl) (fun h => (y h).elim),
        show ∀ v : ℕ, j*v = 0 by simp [x],one_mul,add_zero]
      push_cast; ring_nf
    · simp only [pr true true (fun _ => rfl) (fun _ => rfl),
        pr false true (fun h => (x h).elim) (fun _ => rfl),
        show L-j = 0 by omega,one_mul,zero_mul,add_zero]
      push_cast; ring_nf
    · simp only [pr true true (fun _ => rfl) (fun _ => rfl),
        pr false true (fun h => (x h).elim) (fun _ => rfl),
        pr true false (fun _ => rfl) (fun h => (y h).elim),
        pr false false (fun h => (x h).elim) (fun h => (y h).elim),one_mul]
      push_cast; ring_nf
  · rw [st_lin,st_lin,st_lin]
    simp only [ev,one_mul,st_piece,t]

private def st_small (L j : ℕ) (w p chord : Bool) (V : ℕ → ℤ → ℕ) :=
  let A := st_piece L j w p
  let B := fun f => A f false false V + A f false true V +
    (A f true false V + A f true true V)
  B false + if chord then B true else 0

private lemma st_small_eq (L j o u T F : ℕ) (E : Edges) (w p chord : Bool)
    (hj : j ≤ L) (hw : w = true → chord = true)
    (H : st_state E o u T F) (d : ℤ) (hd : 0 ≤ d) :
    st_small L j w p chord (fun k t => st_val E o u k (d+t)) =
      if d = 0 then
        let n := if chord then 3*L+2 else L+2
        let b := if chord then (if w then 3*j*(L-j)+2*L+1 else j*(3*L+2-3*j))
          else j*(L+2-j)
        if p then n*F + T*b else n*T
      else 0 := by
  have v (k : ℕ) (t : ℤ) (h : k = 0 ∨ (k = 2 ∧ 1 ≤ t) ∨ (k = 1 ∧ 0 ≤ t)) :
      st_val E o u k (d+t) =
      if d = 0 then (if k = 2 ∧ t = 1 then F else if k = 1 ∧ t = 0 then T else 0)
      else 0 := by
    unfold st_val
    rcases h with rfl|⟨rfl,h⟩|⟨rfl,h⟩
    · simp
    · simp [H true (d+t-1) (by omega)]; split_ifs <;> first | rfl | omega
    · simp [H false (d+t) (by omega)]; split_ifs <;> first | rfl | omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : 3*(j+i)+2-3*j = 3*i+2 := by omega
  have e' : j+i+2-j = i+2 := by omega
  cases chord <;> cases w <;> cases p <;> try contradiction
  all_goals
    simp only [st_small,st_piece,if_true,Bool.false_eq_true,if_false]
    simp +decide only [st_kind,Bool.toNat_true,Bool.toNat_false,
      Nat.cast_zero,Nat.cast_one,if_true,if_false]
    simp (disch := norm_num) only [v]
    by_cases hd' : d = 0 <;> simp [hd',e,e',Nat.add_sub_cancel_left] <;> ring

private def st_poly (g : ℕ → ℕ) (L : ℕ) (ch : Bool) (E : Edges) :=
  (st_path g L ++ [(g L,g (L+1)),(g (L+1),g 0)]) ++
    (if ch then (g 0,g L)::E else E)

private lemma st_block (g : ℕ → ℕ) (L j o u : ℕ) (E : Edges) (w p ch : Bool)
    (d : ℤ) (hu : u ≤ o) (hs : st_bound E o)
    (hi : Function.Injective g) (hj : j ≤ L)
    (ho : g (if w then L+1 else 0) = o)
    (hb : ∀ i ≤ L+1, o ≤ g i)
    (he : p = true → g j = o+L+1)
    (cov : ∀ c, st_all (o+L+1) c ↔ st_fix g L j o c ∧ st_int g L c) :
    st_count (st_poly g L ch E) (o+L+1) u p d =
      st_small L j w p ch (fun k t => st_val E o u k (d+t)) := by
  have plus (F : Edges) (a b : Edges → ℕ) :
      st_sum F (fun S => a S + b S) = st_sum F a + st_sum F b := by
    simpa only [one_mul] using st_lin F a b 1 1
  have piece := st_piece_eq g L j o u E w p
  have nil (f : Edges → ℕ) : st_sum [] f = f [] := by simp [st_sum]
  have edge (x : ℕ × ℕ) (S : Edges) (c : st_C) :
      st_ok (x::S) c ↔ c x.1 = c x.2 ∧ st_ok S c := by simp [st_ok]
  have link (c : st_C) : st_link p (c (o+L+1)) (c u) ↔ st_link p (c (g j)) (c u) :=
    ⟨fun h t => by rw [he t]; exact h t,fun h t => by rw [← he t]; exact h t⟩
  cases ch <;> simp only [st_count,st_poly,st_small,if_true,Bool.false_eq_true,if_false]
  all_goals rw [st_app]
  all_goals try rw [st_cons]
  all_goals simp only [st_app,st_cons,nil,plus,add_zero]
  all_goals
    repeat' apply congrArg₂ Nat.add
    all_goals
      refine Eq.trans ?_ (piece _ _ _ d hu hs hi hj ho hb)
      apply st_congr
      intro S _
      apply st_congr
      intro T _
      congr 1
      · simp [Bool.toNat] <;> ring
      · apply propext
        apply forall_congr'
        intro c
        simp only [link,st_ok_app,edge,show ∀ c, st_ok [] c by simp [st_ok],cov,
          st_side,show ∀ v t, st_link false v t ↔ True by simp [st_link],
          show ∀ v t, st_link true v t ↔ v = t by simp [st_link],and_true,true_and]
        try grind only

private def st_key (e : ℕ × ℕ) := Sym2.mk e.1 e.2
private def st_reg (E : Edges) (o : ℕ) :=
  st_bound E o ∧ (∀ e ∈ E, e.1 ≠ e.2) ∧ (E.map st_key).Nodup

private lemma st_path_nd (g : ℕ → ℕ) (n : ℕ) (hi : Function.Injective g) :
    ((st_path g n).map st_key).Nodup := by
  rw [st_path,List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (List.pairwise_lt_range (n := n)).imp
  intro i j h
  simp [Function.comp_def,st_key,Sym2.eq_iff,hi.eq_iff] <;> omega

private lemma st_reg_poly (g : ℕ → ℕ) (L o : ℕ) (ch : Bool) (E : Edges)
    (h : st_reg E o) (hL : 2 ≤ L) (hi : Function.Injective g)
    (hb : ∀ i ≤ L+1, o ≤ g i ∧ g i ≤ o+L+1) :
    st_reg (st_poly g L ch E) (o+L+1) := by
  obtain ⟨bd,ne,nd⟩ := h
  have dis (i j : ℕ) (a : i ≤ L+1) (b : j ≤ L+1) (e : i ≠ j) :
      st_key (g i,g j) ∉ E.map st_key := by
    intro m
    obtain ⟨⟨x,y⟩,hxy,v⟩ := List.mem_map.mp m
    have := bd _ hxy
    have := ne _ hxy
    simp only [st_key,Sym2.eq_iff] at v
    have := hb i a
    have := hb j b
    grind
  have path := st_path_nd g L hi
  have a := hb 0 (by omega)
  have b := hb L (by omega)
  have c := hb (L+1) le_rfl
  unfold st_poly
  refine ⟨?_,?_,?_⟩
  · intro e he
    unfold st_bound at bd
    cases ch <;> simp [st_path] at he <;> grind
  · intro e he
    cases ch <;> simp [st_path] at he <;> grind [Function.Injective]
  · let R : Edges := [(g L,g (L+1)),(g (L+1),g 0)]
    let P := st_path g L ++ R
    have pn : (P.map st_key).Nodup := by
      rw [show P = st_path g L ++ R from rfl,List.map_append,List.nodup_append']
      refine ⟨path,?_,?_⟩
      · simp [R,st_key,Sym2.eq_iff,hi.eq_iff] <;> omega
      · rw [List.disjoint_left]
        intro x hx
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
        obtain ⟨i,mi,rfl⟩ := List.mem_map.mp he
        have := List.mem_range.mp mi
        simp [R,st_key,Sym2.eq_iff,hi.eq_iff] <;> omega
    have fresh (x) (hx : x ∈ P.map st_key) :
        x ∉ E.map st_key ∧ x ≠ st_key (g 0,g L) := by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      simp [P,R,st_path] at he
      rcases he with ⟨i,mi,rfl⟩|rfl|rfl
      all_goals
        refine ⟨dis _ _ (by omega) (by omega) (by omega),?_⟩
        simp [st_key,Sym2.eq_iff,hi.eq_iff] <;> omega
    rw [List.map_append,List.nodup_append']
    refine ⟨pn,?_,?_⟩
    · cases ch
      · exact nd
      · exact List.nodup_cons.mpr ⟨dis 0 L (by omega) (by omega) (by omega),nd⟩
    · rw [List.disjoint_left]
      intro x hx
      obtain ⟨h,k⟩ := fresh x hx
      cases ch
      · exact h
      · exact fun m => (List.mem_cons.mp m).elim k h

private def st_inv (r : ℕ × Edges) (u T F : ℕ) :=
  u ≤ r.1 ∧ st_reg r.2 r.1 ∧ st_state r.2 r.1 u T F

private lemma st_extend (o u T F p m j : ℕ) (E : Edges)
    (H : st_inv (o,E) u T F) (hp : 17 ≤ p) (hm : p%12 = 5)
    (hmode : m ≤ 2) (hpos : m = 2 ∨ 1 ≤ j)
    (hj : if m = 0 then j < p else j ≤ p/3)
    (reset : Bool) (hz : reset = false → m = 0 → j ≤ p-2) :
    let r := extend (o,E) (p,m,j)
    st_inv r (if reset then r.1 else u) (p*T)
      (if reset then 0 else p*F+T*contribution (p,m,j)) := by
  let L := if m = 0 then p-2 else p/3
  let w := decide (m = 2)
  let ch := decide (m ≠ 0)
  let v := if w then L+1 else 0
  let g := fun i => o + labels (L+2) v j i
  have hL : 2 ≤ L := by unfold L; split <;> omega
  have hJ : j < L+2 ∧ j ≠ v := by
    simp only [v,w,decide_eq_true_eq,L]
    split_ifs at hj ⊢ <;> omega
  have hv : v < L+2 := by unfold v; split <;> omega
  obtain ⟨ha,hb⟩ := labels_ends (n := L+2) (by omega) hJ.2
  have hi : Function.Injective g := fun _ _ h => (labels (L+2) v j).injective (Nat.add_left_cancel h)
  have ho : g v = o := by simp [g,ha]
  have he : g j = o+L+1 := by simp [g,hb,add_assoc]
  have bd (i : ℕ) (e : i ≤ L+1) : o ≤ g i ∧ g i ≤ o+L+1 := by
    have := labels_lt hv hJ.1 (show i < L+2 by omega)
    unfold g; omega
  have cover (i : ℕ) (a : o ≤ i) (b : i ≤ o+L+1) : ∃ t ≤ L+1, g t = i := by
    let f : Fin (L+2) → Fin (L+2) := fun t => ⟨_,labels_lt hv hJ.1 t.isLt⟩
    have inj : Function.Injective f := fun x y h => Fin.ext
      ((labels (L+2) v j).injective (congrArg Fin.val h))
    obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj ⟨i-o,by omega⟩
    exact ⟨t,by omega,
      by unfold g; rw [show labels (L+2) v j t = i-o from congrArg Fin.val ht]; omega⟩
  have ex : extend (o,E) (p,m,j) = (o+L+1,st_poly g L ch E) := by
    have n : (if m = 0 then p else p/3+2) = L+2 := by unfold L; split <;> omega
    simp only [extend,n,show L+2-1 = L+1 by omega,show L+2-2 = L by omega,
      show o+(L+2)-1 = o+L+1 by omega]
    have e (i : ℕ) (a : i ∈ List.range L) : (i+1)%(L+2) = i+1 :=
      Nat.mod_eq_of_lt (by simp at a; omega)
    have eq : (List.range L).map (fun i => (g i,g ((i+1)%(L+2)))) = st_path g L :=
      List.map_congr_left (fun i h => by rw [e i h])
    rw [show (if m = 2 then L+1 else 0) = v by simp [v,w]]
    change (_, (List.range (L+2)).map (fun i => (g i,g ((i+1)%(L+2)))) ++ _) = _
    rw [List.range_succ,List.range_succ,List.map_append,List.map_append,eq]
    by_cases h : m = 0 <;> simp [st_poly,ch,h,g,Nat.mod_eq_of_lt (by omega : L+1 < L+2)]
  dsimp only
  rw [ex]
  obtain ⟨hu,reg,state⟩ := H
  change u ≤ o at hu
  refine ⟨by dsimp; split <;> omega,st_reg_poly _ _ _ _ _ reg hL hi bd,?_⟩
  intro q d hd
  let J := if reset then 0 else j
  have hj' : J ≤ L := by
    by_cases a : reset = true
    · simp [J,a]
    have b : reset = false := by cases reset <;> simp_all
    by_cases hm' : m = 0
    · simpa [J,L,a,hm'] using hz b hm'
    · simpa [J,L,a,hm'] using hj
  let D := if reset then d + q.toNat else d
  have hD : 0 ≤ D := by unfold D; split <;> omega
  have eq : st_count (st_poly g L ch E) (o+L+1) (if reset then o+L+1 else u) q d =
      st_count (st_poly g L ch E) (o+L+1) u (if reset then false else q) D := by
    cases reset <;> simp [D,st_count,st_link]
  rw [eq,st_block g L J o u E w (if reset then false else q) ch D hu reg.1 hi hj' ho (fun i h => (bd i h).1)
    (by cases reset <;> simp [J,he]) (by
    intro c
    constructor
    · intro h
      exact ⟨⟨fun i a => h i (by omega),h _ (bd 0 (by omega)).2,h _ (bd J (by omega)).2,
        h _ (bd L (by omega)).2,h _ (bd _ le_rfl).2⟩,fun i _ b => h _ (bd i (by omega)).2⟩
    · rintro ⟨r,t⟩ i h
      by_cases e : i ≤ o
      · exact r.1 i e
      obtain ⟨v',a,rfl⟩ := cover i (by omega) h
      rcases show v' = 0 ∨ v' = L ∨ v' = L+1 ∨ 0 < v' ∧ v' < L by omega with e|e|e|e
      · rw [e]; exact r.2.1
      · rw [e]; exact r.2.2.2.1
      · rw [e]; exact r.2.2.2.2
      · exact t _ e.1 e.2),st_small_eq L J o u T F E w (if reset then false else q) ch hj' (by simp [w,ch] <;> omega) state D hD]
  dsimp only [J,D,w,ch,L]
  have h1 : d + 1 ≠ 0 := by omega
  have h2 : p - 2 + 2 = p := by omega
  have h3 : 3 * (p / 3) + 2 = p := by omega
  cases reset <;> cases q <;> rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with hm' | hm' | hm' <;>
    simp [hm', contribution, h1, h2, h3]

private lemma st_chain (z : List ℕ) (l : List Block) (hz : validZero z) (hl : valid l) :
    st_inv (chain z l) (mid z) (z.prod*(l.map Prod.fst).prod) (z.prod*weightSum l) := by
  have zero (s : ℕ × Edges) (T : ℕ) (h : st_inv s s.1 T 0) :
      let r := (z.map (fun p => (p,0,p-1))).foldl extend s
      st_inv r r.1 (z.prod*T) 0 := by
    induction z generalizing s T with
    | nil => simpa using h
    | cons p z ih =>
      obtain ⟨a,_,b⟩ := hz p (by simp)
      obtain ⟨o,E⟩ := s
      have t := st_extend o o T 0 p 0 (p-1) E h a b (by omega) (by omega)
        (by simp; omega) true (by simp)
      simpa [mul_assoc,mul_left_comm,mul_comm] using
        ih (fun q e => hz q (by simp [e])) _ _ t
  have base : st_inv (0,[]) 0 1 0 := by
    refine ⟨le_rfl,by simp [st_reg,st_bound],?_⟩
    intro p d hd
    cases p <;> simp [st_count,st_sum,st_hit,st_ok,st_link,st_all,show d+1 ≠ 0 by omega]
  have main (s : ℕ × Edges) (u T F : ℕ) (h : st_inv s u T F) :
      st_inv (l.foldl extend s) u (T*(l.map Prod.fst).prod)
        (F*(l.map Prod.fst).prod + T*weightSum l) := by
    induction l generalizing s T F with
    | nil => simpa [weightSum] using h
    | cons b l ih =>
      obtain ⟨p,m,j⟩ := b
      obtain ⟨o,E⟩ := s
      obtain ⟨a,_,b,c,e,f⟩ := hl (p,m,j) (by simp)
      have t := st_extend o u T F p m j E h a b c e (by split_ifs at * <;> omega)
        false (by intro _ hm; simp [hm] at f; omega)
      simpa only [List.foldl_cons,List.map_cons,List.prod_cons,weightSum] using
        (show st_inv (l.foldl extend (extend (o,E) (p,m,j))) u
          (T*(p*(l.map Prod.fst).prod))
          (F*(p*(l.map Prod.fst).prod)+T*(p*weightSum l+(l.map Prod.fst).prod*contribution (p,m,j)))
          from by convert ih (fun q e => hl q (by simp [e])) _ _ _ t using 1 <;> (try simp only [Bool.false_eq_true,if_false]) <;> ring)
  rw [chain,List.foldl_append]
  simpa [prefix_end z hz] using main _ _ _ _ (zero _ _ base)

set_option maxHeartbeats 1000000 in
private lemma st_close (E : Edges) (o u T F n : ℕ) (h : st_inv (o,E) u T F)
    (hn : 2 ≤ n) :
    let A := (u,o+n)::(st_path (fun i => o+i) n ++ E)
    st_reg A (o+n) ∧ st_count A (o+n) 0 false 0 = (n+1)*T+F := by
  obtain ⟨hu,⟨bd,ne,nd⟩,state⟩ := h
  change u ≤ o at hu
  change st_bound E o at bd
  let g := fun i => o+i
  have hi : Function.Injective g := fun _ _ h => Nat.add_left_cancel h
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro e he; simp [st_path] at he; grind [st_bound]
    · intro e he; simp [st_path] at he; grind
    · have path := st_path_nd g n hi
      change (( (u,o+n)::(st_path g n ++ E)).map st_key).Nodup
      simp only [List.map_cons,List.map_append,List.nodup_cons,List.nodup_append',
        path,nd,List.disjoint_left,List.mem_append,true_and]
      simp [st_path,g,st_key,Sym2.eq_iff] <;>
        grind [st_bound]
  · have arc (S : Edges) (hs : S ⊆ E) (p : Bool) :=
      st_arc g n ((p.toNat : ℤ) + S.length - (o+n : ℕ))
        (fun c => st_ok S c ∧ st_link p (c (o+n)) (c u))
        (fun c => st_all o c ∧ c (o+n) = c 0)
        (fun _ _ _ _ h => hi h)
        (by
          intro i a b
          have eq (c : st_C) (y : Bool) (v : ℕ) (hv : v ≤ o) :
              Function.update c (g i) y v = c v := Function.update_of_ne (by unfold g; omega) _ _
          have e : o+n ≠ g i := by unfold g; omega
          refine ⟨by unfold g; omega,?_,?_⟩
          · intro c y
            have ok : st_ok S (Function.update c (g i) y) ↔ st_ok S c := by
              apply forall_congr'; intro v; apply forall_congr'; intro m
              rw [eq c y _ (bd v (hs m)).1,eq c y _ (bd v (hs m)).2]
            dsimp only
            rw [ok,eq c y u hu,Function.update_of_ne e]
          · intro c y
            simp only [st_all,Function.update_of_ne e,eq c y 0 (by omega)]
            exact and_congr (forall_congr' fun v => forall_congr' fun m => by rw [eq c y v m]) Iff.rfl)
        ⟨fun _ _ => rfl,fun _ => rfl⟩ (fun c r => ⟨r.1 o le_rfl,r.2⟩)
    have cov (c : st_C) : st_all (o+n) c ↔
        (st_all o c ∧ c (o+n) = c 0) ∧ st_int g n c := by
      constructor
      · exact fun H => ⟨⟨fun i a => H i (by omega),H _ le_rfl⟩,fun i _ b => H (o+i) (by omega)⟩
      · rintro ⟨⟨r,t⟩,v⟩ i a
        by_cases b : i ≤ o
        · exact r i b
        by_cases e : i = o+n
        · rwa [e]
        simpa [g,Nat.add_sub_of_le (by omega : o ≤ i)] using v (i-o) (by omega) (by omega)
    have leaf (S : Edges) (hs : S ⊆ E) (y : ℕ) (hy : y ≤ o) :
        (∀ c, st_ok S c → c (o+n) = c y → st_all o c ∧ c (o+n) = c 0) ↔
          ∀ c, st_ok S c → st_all o c := by
      constructor
      · intro H c ok i a
        let b := Function.update c (o+n) (c y)
        have e (v : ℕ) (hv : v ≤ o) : b v = c v := Function.update_of_ne (by omega) _ _
        have r := H b (fun v m => by rw [e _ (bd v (hs m)).1,e _ (bd v (hs m)).2,ok _ m])
          (by rw [e _ hy]; simp [b])
        simpa only [e _ a,e 0 (by omega)] using r.1 i a
      · exact fun H c ok a => ⟨H c ok,a.trans (H c ok y hy)⟩
    have both (S : Edges) (hs : S ⊆ E) :
        (∀ c, st_ok S c → c (o+n) = c u → c o = c (o+n) → st_all o c ∧ c (o+n) = c 0) ↔
        ∀ c, st_ok S c → c o = c u → st_all o c := by
      constructor
      · intro H c ok e i a
        let b := Function.update c (o+n) (c u)
        have z (v : ℕ) (hv : v ≤ o) : b v = c v := Function.update_of_ne (by omega) _ _
        have r := H b (fun v m => by rw [z _ (bd v (hs m)).1,z _ (bd v (hs m)).2,ok _ m])
          (by rw [z _ hu]; simp [b]) (by rw [z _ le_rfl]; simp [b,e])
        simpa only [z _ a,z 0 (by omega)] using r.1 i a
      · intro H c ok e a
        have r := H c ok (a.trans e)
        exact ⟨r,e.trans (r u hu)⟩
    have plus (a b : Edges → ℕ) : st_sum E a + st_sum E b = st_sum E (fun S => a S + b S) :=
      by simpa using (st_lin E a b 1 1).symm
    change st_count ((u,o+n)::(st_path g n ++ E)) _ _ _ _ = _
    rw [show (n+1)*T+F = (n+1)*st_count E o u false 0 + 1*st_count E o u true 0 by
      simp [state false 0 le_rfl,state true 0 le_rfl]]
    unfold st_count
    rw [st_cons,st_app,st_app,plus,← st_lin]
    apply st_congr
    intro S hs
    refine Eq.trans ?_ ((congrArg₂ (fun x y : ℕ => x + y) (arc S hs false) (arc S hs true)).trans ?_)
    · apply congrArg₂ Nat.add <;> apply st_congr <;> intro A _ <;> congr 1
      all_goals
        first
        | (apply propext
           apply forall_congr'
           intro c
           simp only [cov,st_ok_app,
             show ∀ e T c, st_ok (e::T) c ↔ c e.1 = c e.2 ∧ st_ok T c by simp [st_ok],
             st_link,Bool.false_eq_true,false_implies,true_implies,and_true]
           try grind only)
        | (simp only [List.length_cons,List.length_append,Bool.toNat_false,Bool.toNat_true,
             Nat.cast_add,Nat.cast_one,Nat.cast_zero]; ring)
    · have bad : ¬ ∀ c, st_ok S c → st_all o c ∧ c (o+n) = c 0 := by
        intro H
        have z (v : ℕ) (a : v ≤ o) : decide (v = o+n) = false := by simp; omega
        have r := (H (fun i => decide (i = o+n)) (fun v m =>
          (z _ (bd v (hs m)).1).trans (z _ (bd v (hs m)).2).symm)).2
        simp [z 0 (by omega)] at r
      have none (t : ℤ) : st_hit t (∀ c, st_ok S c → st_all o c ∧ c (o+n) = c 0) = 0 :=
        by simp [st_hit,bad]
      have rev := leaf S hs o le_rfl
      rw [show (∀ c, st_ok S c → c (o+n) = c o → st_all o c ∧ c (o+n) = c 0) ↔
          (∀ c, st_ok S c → c o = c (o+n) → st_all o c ∧ c (o+n) = c 0) by grind] at rev
      simp only [g,Nat.add_zero,st_link,Bool.false_eq_true,false_implies,true_implies,
        and_true,and_imp,none,both S hs,leaf S hs u hu,rev,Bool.toNat_true,Bool.toNat_false,
        Nat.cast_add,Nat.cast_one,Nat.cast_zero]
      ring_nf

-- Recover the ordered selection from the unordered graph.
private lemma st_filter {S E : Edges} (h : S.Sublist E) (nd : E.Nodup) :
    E.filter (fun e => decide (e ∈ S)) = S := by
  induction h with
  | slnil => rfl
  | @cons l₁ l₂ e h ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    simp [show e ∉ l₁ from fun m => a (h.subset m),ih b]
  | @cons_cons l₁ l₂ e h ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    refine Eq.trans ?_ (ih b)
    apply List.filter_congr
    intro v m
    simp [show v ≠ e from fun t => a (t ▸ m)]

set_option maxHeartbeats 1000000 in
private lemma st_graph_count (o : ℕ) (E : Edges) (reg : st_reg E o)
    (G : SimpleGraph (Fin (o+1)))
    (adj : ∀ i j, G.Adj i j ↔ entry E i j = true) :
    spanningTrees G = st_count E o 0 false 0 := by
  classical
  let f := fun i => Fin.ofNat (o+1) i
  let key := fun e : ℕ × ℕ => Sym2.mk (f e.1) (f e.2)
  let A := fun S : Edges => (S.map key).toFinset
  let B := fun S : Edges => SimpleGraph.fromEdgeSet (A S : Set (Sym2 (Fin (o+1))))
  have val (i : ℕ) (h : i ≤ o) : (f i).val = i := Nat.mod_eq_of_lt (by omega)
  have nd : (E.map key).Nodup := by
    apply List.Nodup.of_map (Sym2.map Fin.val)
    rw [List.map_map,List.map_congr_left (l := E) (f := Sym2.map Fin.val ∘ key) (g := st_key) (by
      intro e he
      simp [Function.comp_def,key,st_key,val _ (reg.1 e he).1,val _ (reg.1 e he).2])]
    exact reg.2.2
  have no (e) (he : e ∈ E) : f e.1 ≠ f e.2 := by
    intro h
    have := congrArg Fin.val h
    rw [val _ (reg.1 e he).1,val _ (reg.1 e he).2] at this
    exact reg.2.1 _ he this
  have es (S : Edges) (hs : S ⊆ E) : (B S).edgeSet = ↑(A S) := by
    unfold B
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext x
    simp only [Set.mem_sdiff,Finset.mem_coe,and_iff_left_iff_imp]
    intro h
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact fun t => no e (hs m) (Sym2.mk_isDiag_iff.mp t)
  have top : B E = G := by
    ext i j
    rw [adj]
    change (B E).Adj i j ↔ _
    rw [show (B E).Adj i j ↔ Sym2.mk i j ∈ (B E).edgeSet from Iff.rfl,es E (by exact fun _ h => h)]
    simp only [Finset.mem_coe,A,List.mem_toFinset,List.mem_map,entry,Bool.and_eq_true,
      Bool.or_eq_true,bne_iff_ne,List.contains_iff_mem]
    constructor
    · rintro ⟨⟨x,y⟩,m,h⟩
      have a := reg.1 _ m
      have b := no _ m
      simp only [key,Sym2.eq_iff] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨b,Or.inl (by rwa [val x a.1,val y a.2])⟩
      · exact ⟨b.symm,Or.inr (by rwa [val x a.1,val y a.2])⟩
    · have idf (i : Fin (o+1)) : f i.val = i := Fin.ext (val _ (by omega))
      rintro ⟨_,m|m⟩
      · exact ⟨_,m,by simp [key,idf]⟩
      · exact ⟨_,m,by simp [key,idf,Sym2.eq_iff]⟩
  let Q := fun S : Edges => S.length = o ∧ ∀ c, st_ok S c → st_all o c
  have test (S : Edges) (hs : S.Sublist E) : (B S).IsTree ↔ Q S := by
    have card : Nat.card (B S).edgeSet = S.length := by
      rw [es S hs.subset]
      change Nat.card (↥(A S)) = _
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      simpa [A] using List.toFinset_card_of_nodup (nd.sublist (hs.map key))
    have keep (e) (m : e ∈ S) : (B S).Adj (f e.1) (f e.2) := by
      rw [← SimpleGraph.mem_edgeSet,es S hs.subset]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩)
    rw [SimpleGraph.isTree_iff_connected_and_card,card,Nat.card_fin]
    constructor
    · rintro ⟨con,h⟩
      refine ⟨by omega,fun c ok i a => ?_⟩
      have eq (x y : Fin (o+1)) (m : (B S).Adj x y) : c x.val = c y.val := by
        rw [← SimpleGraph.mem_edgeSet,es S hs.subset] at m
        obtain ⟨e,t,v⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
        have r := reg.1 e (hs.subset t)
        have z : c (f e.1).val = c (f e.2).val := by rw [val _ r.1,val _ r.2,ok e t]
        rcases Sym2.eq_iff.mp v with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact z
        · exact z.symm
      have reach (x y : Fin (o+1)) (r : (B S).Reachable x y) : c x.val = c y.val := by
        rw [SimpleGraph.reachable_iff_reflTransGen] at r
        induction r with
        | refl => rfl
        | tail _ m ih => exact ih.trans (eq _ _ m)
      exact reach ⟨i,by omega⟩ 0 (con _ _)
    · rintro ⟨h,H⟩
      refine ⟨⟨?_⟩, by omega⟩
      intro x y
      let c := fun i => decide ((B S).Reachable x (f i))
      have ok : st_ok S c := by
        intro e m
        have r := (keep e m).reachable
        exact decide_eq_decide.mpr ⟨fun t => t.trans r,fun t => t.trans r.symm⟩
      have t := (H c ok x.val (by omega)).trans (H c ok y.val (by omega)).symm
      have idf (i : Fin (o+1)) : f i.val = i := Fin.ext (val _ (by omega))
      simpa [c,idf,SimpleGraph.Reachable.rfl] using t
  let L := E.sublists.filter (fun S => decide (Q S))
  have mem (S : Edges) : S ∈ L ↔ S.Sublist E ∧ (B S).IsTree := by
    simp only [L,List.mem_filter,List.mem_sublists,decide_eq_true_eq]
    exact and_congr_right fun h => (test S h).symm
  let X := {H : SimpleGraph (Fin (o+1)) // H ≤ G ∧ H.IsTree}
  let toList := fun H : X => E.filter fun e => decide (key e ∈ H.val.edgeSet)
  have back (H : X) : B (toList H) = H.val := by
    apply SimpleGraph.edgeSet_injective
    rw [es (toList H) List.filter_sublist.subset]
    have htop : G.edgeSet = ↑(A E) := by rw [← top, es E (fun _ h => h)]
    have sub : H.val.edgeSet ⊆ ↑(A E) :=
      (SimpleGraph.edgeSet_subset_edgeSet.mpr H.property.1).trans htop.subset
    ext x
    simp only [A,Finset.mem_coe,List.mem_toFinset,List.mem_map,toList,List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨e,⟨_,m⟩,rfl⟩; exact m
    · intro h
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (sub h))
      exact ⟨e,⟨m,h⟩,rfl⟩
  let Y := {S : Edges // S ∈ L.toFinset}
  have sub (S : Y) := (mem S.val).mp (List.mem_toFinset.mp S.property)
  let equiv : X ≃ Y := {
    toFun := fun H => ⟨toList H,List.mem_toFinset.mpr ((mem _).mpr
      ⟨List.filter_sublist,by rw [back]; exact H.property.2⟩)⟩
    invFun := fun S => ⟨B S.val,by
      rw [← top,← SimpleGraph.edgeSet_subset_edgeSet,es _ (sub S).1.subset,es E (fun _ h => h)]
      exact fun _ m => List.mem_toFinset.mpr (((sub S).1.map key).subset (List.mem_toFinset.mp m)),
      (sub S).2⟩
    left_inv := fun H => Subtype.ext (back H)
    right_inv := by
      intro S
      apply Subtype.ext
      dsimp only [toList]
      refine Eq.trans ?_ (st_filter (sub S).1 (List.Nodup.of_map key nd))
      apply List.filter_congr
      intro e he
      rw [decide_eq_decide, es _ (sub S).1.subset]
      simp only [Finset.mem_coe, A, List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨v,m,t⟩ => (List.inj_on_of_nodup_map nd ((sub S).1.subset m) he t) ▸ m,
        fun m => ⟨e,m,rfl⟩⟩ }
  change Nat.card X = _
  rw [Nat.card_congr equiv]
  change Nat.card (↥(L.toFinset)) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup
    ((List.Nodup.of_map key nd).sublists.filter _)]
  unfold st_count st_sum
  induction E.sublists with
  | nil => simp
  | cons S l ih =>
    have test' : (0 + ((false.toNat : ℕ) : ℤ) + S.length - o = 0 ∧
        ∀ c, st_ok S c → st_link false (c o) (c 0) → st_all o c) ↔ Q S := by
      simp [Q,st_link,sub_eq_zero]
    have hhit : st_hit (0 + ((false.toNat : ℕ) : ℤ) + S.length - o)
        (∀ c, st_ok S c → st_link false (c o) (c 0) → st_all o c) =
        if Q S then 1 else 0 := by
      simp only [st_hit]
      by_cases h : Q S
      · rw [if_pos (test'.mpr h), if_pos h]
      · rw [if_neg (mt test'.mp h), if_neg h]
    rw [List.filter_cons, List.map_cons, List.sum_cons, hhit]
    by_cases h : Q S
    · simp [h, ih]; omega
    · simp [h, ih]

private theorem necklace_spanningTrees (z : List ℕ) (l : List Block) (k : ℕ)
    (hk : 3 ≤ k) (hz : validZero z) (hl : valid l) :
    spanningTrees (necklaceGraph z l k) = z.prod * (totals l k).2 := by
  let r := chain z l
  have h := st_chain z l hz hl
  have c := st_close r.2 r.1 (mid z) (z.prod*(l.map Prod.fst).prod) (z.prod*weightSum l) (k-1) h (by omega)
  have a : size z l k = r.1+(k-1)+1 := by change r.1+k = _; omega
  have b : size z l k-1 = r.1+(k-1) := by omega
  have bridge (v : ℕ) (G : SimpleGraph (Fin v)) (e : v = r.1+(k-1)+1)
      (adj : ∀ i j, G.Adj i j ↔ entry (edges z l k) i j = true) :
      spanningTrees G = z.prod * (totals l k).2 := by
    subst v
    have reg : st_reg (edges z l k) (r.1+(k-1)) := by
      unfold edges
      simp only [b]
      simpa [st_path,add_assoc,r] using c.1
    rw [st_graph_count _ _ reg G adj,totals_eq]
    have eq := c.2
    rw [show k-1+1 = k by omega] at eq
    unfold edges
    simp only [b]
    convert eq using 1
    · simp [st_path,r,add_assoc]
    · ring
  exact bridge _ (necklaceGraph z l k) a (fun _ _ => Iff.rfl)

-- The two graph obligations are kept explicit until their proofs are available.
private theorem assemble
    (drawing : ∀ (z : List ℕ) (l : List Block) (k : ℕ), 3 ≤ k →
      validZero z → valid l → IsPlanar (necklaceGraph z l k))
    (count : ∀ (z : List ℕ) (l : List Block) (k : ℕ), 3 ≤ k →
      validZero z → valid l →
      spanningTrees (necklaceGraph z l k) = z.prod * (totals l k).2) :
    H1 → H2 → OMA.R_mo_415994_R1.H2 := by
  rintro ⟨C,d,hprime⟩ h₂
  obtain ⟨select,build,hpoly,spec⟩ := h₂ C d hprime
  refine ⟨select,build,hpoly,?_⟩
  intro N hN
  obtain ⟨good,small,realize⟩ := spec N hN
  refine ⟨good,small,?_⟩
  intro cert
  obtain ⟨z,l,k,hk,hz,hl,hN',hb⟩ := realize cert
  refine ⟨size z l k,necklaceGraph z l k,drawing z l k hk hz hl,?_,?_⟩
  · rw [encode_necklace]
    exact hb
  · exact (count z l k hk hz hl).trans hN'.symm

end Helpers

theorem main : H1 → H2 → OMA.R_mo_415994_R1.H2 :=
  assemble necklace_planar necklace_spanningTrees

end OMA.R_mo_415994_R1_H2_R1
