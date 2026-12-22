import OMAReductions.R_arxiv_1909_07141_R1_H1_R1_H1_R1
import Mathlib
/-
Disproportionate division for three colours. Source: Crew, Narayanan and
Spirkl, arXiv 1909.07141. Statement by @tatashbar; reductions by
@ryansolves and @Brean0. Directed chain proof by Astra 6.3 Medium.

Each colour sends a clockwise arc through its quota of successive gaps,
starting at a uniformly selected bead. Draw an edge when an arc covers
another selected bead. On three vertices the number of two-edge directed
paths with distinct vertices plus the number of vertices with no outgoing
edge is at least two. Averaging gives a residual product bound and hence
a choice of arc leaving affordable quotas for the two remaining colours.

The interval feasibility criterion follows Erel Segal-Halevi's analysis
of MathOverflow 242112 and the parent reduction. For geometric assembly
we reuse the following WindowDivision helpers by @AlexZander-666 from
https://github.com/lefttosolve2/open-math-agents/pull/186433 (Apache-2.0),
upstream proof arxiv-1909.07141.R1.H1.R1.H1.R1.H2, blob
bb1edd37fd9f2ee540ea10540eaaafd8f8a8baf5. Unneeded lemmas omitted. The make_band lemma additionally records the
start endpoint in the witness, with the residual destructuring adjusted.
-/
-- Uses the merged disproportionate division reductions, Apache-2.0.
namespace WindowDivision
open Finset
open OMA.R_arxiv_1909_07141_R1_H1_R1_H1_R1

structure Band (L : ℕ) where
  lo : Fin (L+1)
  hi : Fin (L+1)
  wrap : Bool

def Band.hit {L} (b : Band L) (h : ℕ) : Prop :=
  if b.wrap then b.lo.val ≤ h ∨ h < b.hi.val else b.lo.val ≤ h ∧ h < b.hi.val

instance {L} (b : Band L) (h : ℕ) : Decidable (b.hit h) := by unfold Band.hit; infer_instance

def before {L} (A : Finset (Fin L)) (x : Fin L) := (A.filter (· < x)).card

lemma before_mono {L} (A : Finset (Fin L)) : Monotone (before A) := by
  intro x y h
  exact card_le_card (monotone_filter_right A fun _ _ t ↦ t.trans_le h)

lemma before_ord {L M} (A : Finset (Fin L)) (hc : A.card = M) (i : Fin M) :
    before A (A.orderEmbOfFin hc i) = i.val := by
  let e := A.orderEmbOfFin hc
  change (A.filter (· < e i)).card = _
  conv_lhs => arg 1; arg 2; rw [← A.map_orderEmbOfFin_univ hc]
  rw [filter_map, card_map]
  have eq : univ.filter ((· < e i) ∘ e.toEmbedding) = Iio i := by
    ext j
    simp [e]
  rw [eq, Fin.card_Iio]

lemma ord_lt_iff {L M} (A : Finset (Fin L)) (hc : A.card = M) (i : Fin M) (x : Fin L) :
    A.orderEmbOfFin hc i < x ↔ i.val < before A x := by
  let e := A.orderEmbOfFin hc
  change e i < x ↔ _
  rw [← before_ord A hc i]
  constructor
  · intro hi
    apply card_lt_card
    apply Finset.ssubset_iff_of_subset (monotone_filter_right A fun _ _ t ↦ lt_trans t hi) |>.2
    exact ⟨e i, mem_filter.mpr ⟨A.orderEmbOfFin_mem hc i, hi⟩, by simp [e]⟩
  · exact fun h ↦ lt_of_not_ge fun hn ↦ (before_mono A hn).not_gt h

lemma mod_small {M x : ℕ} (hx : x < 2*M) :
    x % M = if M ≤ x then x-M else x := by
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma gap_test {M : ℕ} [NeZero M] (t k d : ℕ) (ht : t < M) (hk : k < M) (hd : d ≤ M) :
    (∃ j < k, Fin.ofNat M (t+1) + Fin.ofNat M j = Fin.ofNat M d) ↔
    (if t+k < M then t < d ∧ d ≤ t+k else t < d ∨ d ≤ t+k-M) := by
  have calc_eq (j : ℕ) (hj : j < k) :
      Fin.ofNat M (t+1) + Fin.ofNat M j = Fin.ofNat M d ↔
        t+1+j = d ∨ t+1+j = d+M := by
    rw [Fin.ofNat_add, Fin.ext_iff]
    change (t + 1 + j % M) % M = d % M ↔ _
    rw [Nat.mod_eq_of_lt (by omega : j < M), mod_small (by omega), mod_small (by omega)]
    split_ifs <;> omega
  constructor
  · rintro ⟨j, hj, he⟩
    have := (calc_eq j hj).mp he
    split_ifs <;> omega
  · intro h
    by_cases htd : t < d
    · refine ⟨d-(t+1), ?_, ?_⟩
      · split_ifs at h <;> omega
      · apply (calc_eq _ (by split_ifs at h <;> omega)).mpr
        omega
    · refine ⟨d+M-(t+1), ?_, ?_⟩
      · split_ifs at h <;> omega
      · apply (calc_eq _ (by split_ifs at h <;> omega)).mpr
        omega

/-- Consecutive occurrences give one cyclic interval. Its foreign beads are exactly the
selected gap classes, including the class across the original word boundary. -/
lemma make_band {L M} [NeZero M] (A : Finset (Fin L)) (hc : A.card = M)
    (s : Fin M) (k : ℕ) (hk : k < M) :
    ∃ b : Band L, b.lo = (A.orderEmbOfFin hc (s - 1)).castSucc ∧ (A.filter (fun x ↦ b.hit x.val)).card = k+1 ∧
      ∀ x ∉ A, b.hit x.val ↔
        ∃ j < k, s + Fin.ofNat M j = Fin.ofNat M (before A x) := by
  classical
  let t : Fin M := s - 1
  have start : Fin.ofNat M (t.val+1) = s := by
    rw [Nat.add_comm, ← Fin.ofNat_add 1 t]
    change 1 + (s - 1) = s
    abel
  let r := Fin.ofNat M (t.val+k)
  let e := A.orderEmbOfFin hc
  let b : Band L := ⟨(e t).castSucc, (e r).succ, decide (M ≤ t.val+k)⟩
  have rval : r.val = if M ≤ t.val+k then t.val+k-M else t.val+k := by
    exact mod_small (by have := t.isLt; omega)
  have form (x : Fin L) : b.hit x.val ↔
      if M ≤ t.val+k then e t ≤ x ∨ x ≤ e r else e t ≤ x ∧ x ≤ e r := by
    simp only [Band.hit, b, decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ, Nat.lt_succ_iff,
      Fin.le_iff_val_le_val]
  refine ⟨b, rfl, ?_, ?_⟩
  · conv_lhs => arg 1; arg 2; rw [← A.map_orderEmbOfFin_univ hc]
    rw [filter_map, card_map]
    by_cases hw : M ≤ t.val+k
    · have eq : univ.filter ((fun x : Fin L ↦ b.hit x.val) ∘ e.toEmbedding) =
          (Ioo r t)ᶜ := by
        ext j
        simp [form, hw, e]
        omega
      rw [eq, card_compl, Fin.card_Ioo, Fintype.card_fin]
      rw [if_pos hw] at rval
      have := t.isLt
      omega
    · have eq : univ.filter ((fun x : Fin L ↦ b.hit x.val) ∘ e.toEmbedding) = Icc t r := by
        ext j
        simp [form, hw, e]
      rw [eq, Fin.card_Icc]
      rw [if_neg hw] at rval
      omega
  · intro x hx
    have ne (i : Fin M) : e i ≠ x := fun he ↦ hx (he ▸ A.orderEmbOfFin_mem hc i)
    have lower : e t ≤ x ↔ t.val < before A x := by
      rw [le_iff_lt_or_eq, or_iff_left (ne t)]
      exact ord_lt_iff A hc t x
    have upper : x ≤ e r ↔ before A x ≤ r.val := by
      simpa only [not_lt] using (ord_lt_iff A hc r x).not
    have hd : before A x ≤ M := hc ▸ card_le_card (filter_subset _ _)
    rw [form, ← start, gap_test t.val k _ t.isLt hk hd]
    by_cases hw : M ≤ t.val+k <;> simp [hw, lower, upper, rval, show (t.val+k<M) ↔ ¬ M≤t.val+k by omega]

lemma band_count {L M} [NeZero M] (A D : Finset (Fin L)) (b : Band L)
    (s : Fin M) (k : ℕ) (hk : k ≤ M)
    (h : ∀ x ∈ D, b.hit x.val ↔ ∃ j < k, s+Fin.ofNat M j = Fin.ofNat M (before A x)) :
    (D.filter (fun x ↦ b.hit x.val)).card =
      ∑ j ∈ range k, (D.filter fun x ↦ Fin.ofNat M (before A x) = s+Fin.ofNat M j).card := by
  classical
  let f (j : ℕ) := s+Fin.ofNat M j
  let g (x : Fin L) := Fin.ofNat M (before A x)
  have inj : Set.InjOn f (↑(range k)) := by
    intro x hx y hy hxy
    have he := add_left_cancel hxy
    have H := congrArg Fin.val he
    change x % M = y % M at H
    simpa [Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hx) hk),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hy) hk)] using H
  change _ = ∑ j ∈ range k, (D.filter fun x ↦ g x = f j).card
  rw [← sum_image (f := fun r ↦ (D.filter fun x ↦ g x = r).card) inj, sum_card_fiberwise_eq_card_filter]
  congr 1
  apply filter_congr
  intro x hx
  simpa only [mem_image, mem_range, f, g] using h x hx

def Band.empty (L : ℕ) : Band L := ⟨0,0,false⟩

/-- Averaging over starts gives a second interval in the surviving populations. -/
lemma residual {L : ℕ} (A D : Finset (Fin L)) (hdis : Disjoint A D) (p q : ℕ)
    (hp : p ≤ A.card) (hq : q ≤ D.card)
    (hfrac : p * D.card + q * A.card ≤ A.card * D.card) :
    ∃ b : Band L, p ≤ (A.filter (fun x ↦ b.hit x.val)).card ∧
      q ≤ (D.filter (fun x ↦ ¬b.hit x.val)).card := by
  classical
  by_cases hz : p = 0
  · exact ⟨Band.empty L, by omega, by simpa [Band.empty, Band.hit] using hq⟩
  have hp0 : 0 < A.card := by omega
  let : NeZero A.card := ⟨hp0.ne'⟩
  let g (r : Fin A.card) := (D.filter fun x ↦ Fin.ofNat A.card (before A x) = r).card
  have hg : ∑ r, g r = D.card := by
    simpa [g] using sum_card_fiberwise_eq_card_filter D univ
      (fun x ↦ Fin.ofNat A.card (before A x))
  have hbound : (p-1) * D.card ≤ A.card * (D.card-q) := by
    rw [Nat.mul_sub]
    rw [Nat.mul_comm q] at hfrac
    have he := Nat.mul_le_mul_right D.card (Nat.sub_le p 1)
    omega
  obtain ⟨s,hs⟩ := some_le (fun s ↦ ∑ j ∈ range (p-1), g (s+Fin.ofNat A.card j))
    (D.card-q) (by rw [sum_window, hg]; exact hbound)
  obtain ⟨b, _, hA, Hb⟩ := make_band A rfl s (p-1) (by omega)
  have hD := band_count A D b s (p-1) (by omega)
    (fun x hx ↦ Hb x (fun hx' ↦ disjoint_left.mp hdis hx' hx))
  change (D.filter _).card = ∑ j ∈ range (p-1), g (s+Fin.ofNat A.card j) at hD
  have htotal := card_filter_add_card_filter_not (s := D) (fun x ↦ b.hit x.val)
  exact ⟨b, by omega, by omega⟩

def pop {L} (w : Fin L → Fin 3) (i : Fin 3) : Finset (Fin L) := univ.filter (w · = i)

def pref {L} (S : Finset (Fin L)) (x : Fin (L+1)) := (S.filter (·.val < x.val)).card

lemma pref_mono {L} (S : Finset (Fin L)) : Monotone (pref S) := by
  intro x y h
  exact card_le_card (monotone_filter_right S fun _ _ t ↦ Nat.lt_of_lt_of_le t h)

lemma pref_diff {L} (S : Finset (Fin L)) (x y : Fin (L+1)) (h : x ≤ y) :
    pref S y - pref S x = (S.filter fun p ↦ x.val ≤ p.val ∧ p.val < y.val).card := by
  have hh := card_filter_add_card_filter_not (s := S.filter (·.val < y.val)) (·.val < x.val)
  rw [filter_filter, filter_filter] at hh
  have h₁ : S.filter (fun p ↦ p.val < y.val ∧ p.val < x.val) = S.filter (·.val < x.val) :=
    filter_congr fun _ _ ↦ ⟨And.right, fun t ↦ ⟨Nat.lt_of_lt_of_le t h,t⟩⟩
  have h₂ : S.filter (fun p ↦ p.val < y.val ∧ ¬p.val < x.val) =
      S.filter (fun p ↦ x.val ≤ p.val ∧ p.val < y.val) := filter_congr fun _ _ ↦ by omega
  rw [h₁, h₂] at hh
  unfold pref
  omega

lemma telescope (p : Fin 6 → ℕ) (hp : Monotone p) :
    (∑ j : Fin 5, (p j.succ - p j.castSucc)) = p 5 - p 0 := by
  have h (j : Fin 5) := hp (Fin.castSucc_le_succ j)
  have h0 : p 0 ≤ p 1 := h 0
  have h1 : p 1 ≤ p 2 := h 1
  have h2 : p 2 ≤ p 3 := h 2
  have h3 : p 3 ≤ p 4 := h 3
  have h4 : p 4 ≤ p 5 := h 4
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
  change (p 1 - p 0) + ((p 2 - p 1) + ((p 3 - p 2) + ((p 4 - p 3) + (p 5 - p 4)))) = _
  omega

def owner {L} (b d : Band L) (u v z : Fin 3) (x : ℕ) : Fin 3 :=
  if b.hit x then u else if d.hit x then v else z

/-- Sorting the four endpoints produces linear pieces on which both interval tests are constant. -/
lemma assemble {L} (w : Fin L → Fin 3) (a : Fin 3 → ℕ) (b d : Band L) (u v z : Fin 3)
    (hc : ∀ i, a i ≤ ((pop w i).filter fun x ↦ owner b d u v z x.val = i).card) :
    ∃ (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
      Monotone q ∧ q 0 = 0 ∧ q (Fin.last 5) = Fin.last L ∧
      ∀ i, a i ≤ ∑ j, if o j = i then pref (pop w i) (q j.succ) -
        pref (pop w i) (q j.castSucc) else 0 := by
  classical
  let cuts : Fin 6 → Fin (L+1) := ![0,b.lo,b.hi,d.lo,d.hi,Fin.last L]
  let q := cuts ∘ Tuple.sort cuts
  have hm : Monotone q := Tuple.monotone_sort cuts
  have contains (i : Fin 6) : ∃ k, q k = cuts i := by
    obtain ⟨k, hk⟩ := (Tuple.sort cuts).surjective i
    exact ⟨k, congrArg cuts hk⟩
  obtain ⟨k₀, hk₀⟩ := contains 0
  obtain ⟨k₁, hk₁⟩ := contains 5
  have hz : q 0 = 0 := le_antisymm ((hm (Fin.zero_le k₀)).trans_eq hk₀) (Fin.zero_le _)
  have he : q (Fin.last 5) = Fin.last L :=
    le_antisymm (Fin.le_last _) (hk₁.symm.trans_le (hm (Fin.le_last k₁)))
  let f := owner b d u v z
  refine ⟨q, fun j ↦ f (q j.castSucc).val, hm, hz, he, ?_⟩
  intro i
  let S := pop w i
  let G := S.filter fun x ↦ f x.val = i
  have st (j : Fin 5) (x : Fin L) (hx : (q j.castSucc).val ≤ x.val) (hy : x.val < (q j.succ).val) :
      f x.val = f (q j.castSucc).val := by
    have fixed (c : Fin (L+1)) (hc : ∃ k, q k = c) :
        c.val ≤ x.val ↔ c.val ≤ (q j.castSucc).val := by
      obtain ⟨k,rfl⟩ := hc
      refine ⟨fun H ↦ ?_, fun H ↦ H.trans hx⟩
      by_cases hk : k ≤ j.castSucc
      · exact hm hk
      · have hl : j.succ ≤ k := Nat.succ_le_of_lt (lt_of_not_ge hk : j.castSucc < k)
        have hh : (q j.succ).val ≤ (q k).val := hm hl
        omega
    have stable (m : Band L) (hl : ∃ k, q k = m.lo) (hr : ∃ k, q k = m.hi) :
        m.hit x.val ↔ m.hit (q j.castSucc).val := by
      have h₁ := fixed m.lo hl
      have h₂ := (fixed m.hi hr).not
      simp only [not_le] at h₂
      simp only [Band.hit, h₁, h₂]
    have hB := stable b (contains 1) (contains 2)
    have hD := stable d (contains 3) (contains 4)
    simp only [f, owner, hB, hD]
  have term (j : Fin 5) :
      (if f (q j.castSucc).val = i then pref S (q j.succ) - pref S (q j.castSucc) else 0) =
        pref G (q j.succ) - pref G (q j.castSucc) := by
    rw [pref_diff _ _ _ (hm (Fin.castSucc_le_succ j)), pref_diff _ _ _ (hm (Fin.castSucc_le_succ j))]
    by_cases H : f (q j.castSucc).val = i
    · rw [if_pos H]
      congr 1
      ext x
      simp only [G, mem_filter]
      constructor
      · rintro ⟨hx,hx₁,hx₂⟩
        exact ⟨⟨hx, (st j x hx₁ hx₂).trans H⟩,hx₁,hx₂⟩
      · tauto
    · rw [if_neg H, eq_comm, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro x h
      simp only [G, mem_filter] at h
      exact H ((st j x h.2.1 h.2.2).symm.trans h.1.2)
  change a i ≤ ∑ j, if f _ = i then pref S _ - pref S _ else 0
  calc
    a i ≤ G.card := hc i
    _ = pref G (q 5) - pref G (q 0) := by
      change _ = pref G (q (Fin.last 5)) - pref G (q 0)
      rw [he, hz]
      simp [pref, Fin.is_lt]
    _ = ∑ j : Fin 5, (pref G (q j.succ) - pref G (q j.castSucc)) :=
      (telescope (fun k ↦ pref G (q k)) ((pref_mono G).comp hm)).symm
    _ = _ := sum_congr rfl fun j _ ↦ (term j).symm

def Fits {L} (w : Fin L → Fin 3) (a : Fin 3 → ℕ) : Prop :=
  ∃ (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
    Monotone q ∧ q 0 = 0 ∧ q (Fin.last 5) = Fin.last L ∧
    ∀ i, a i ≤ ∑ j, if o j = i then pref (pop w i) (q j.succ) -
        pref (pop w i) (q j.castSucc) else 0

def losses {L} (w : Fin L → Fin 3) (b : Band L) (i : Fin 3) :=
  ((pop w i).filter fun x ↦ b.hit x.val).card

lemma finish {L N} (w : Fin L → Fin 3) (a : Fin 3 → ℕ) (bal : ∀ i, (pop w i).card = N)
    (b : Band L) (u v z : Fin 3) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hu : a u ≤ losses w b u) (hv : a v ≤ N-losses w b v) (hz : a z ≤ N-losses w b z)
    (hf : a v * (N-losses w b z) + a z * (N-losses w b v) ≤
      (N-losses w b v) * (N-losses w b z)) : Fits w a := by
  classical
  let rem (i : Fin 3) := (pop w i).filter fun x ↦ ¬b.hit x.val
  have size (i) : (rem i).card = N-losses w b i := by
    have h := card_filter_add_card_filter_not (s := pop w i) (fun x ↦ b.hit x.val)
    rw [bal] at h
    change losses w b i + (rem i).card = N at h
    omega
  have dis : Disjoint (rem v) (rem z) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [rem, pop, mem_filter, mem_univ, true_and] at hx hy
    exact hvz (hx.1.symm.trans hy.1)
  obtain ⟨d,hv',hz'⟩ := residual (rem v) (rem z) dis (a v) (a z)
    (by rwa [size]) (by rwa [size]) (by rwa [size,size])
  apply assemble w a b d u v z
  intro i
  have choices : i = u ∨ i = v ∨ i = z := by
    by_contra! hn
    obtain ⟨_,_⟩ := hn
    omega
  rcases choices with rfl | rfl | rfl
  · refine hu.trans (card_le_card ?_)
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, by simp [owner, hx.2]⟩
  · refine hv'.trans (card_le_card ?_)
    intro x hx
    simp only [rem, mem_filter] at hx
    exact mem_filter.mpr ⟨hx.1.1, by simp [owner, hx.1.2, hx.2]⟩
  · refine hz'.trans (card_le_card ?_)
    intro x hx
    simp only [rem, mem_filter] at hx
    exact mem_filter.mpr ⟨hx.1.1, by simp [owner, hx.1.2, hx.2]⟩

lemma pref_pop {L} (w : Fin L → Fin 3) (i : Fin 3) (j : Fin (L+1)) :
    pref (pop w i) j = (univ.filter fun h : Fin L ↦ h.val < j.val ∧ w h = i).card := by
  simp only [pref, pop, filter_filter, and_comm]

end WindowDivision

open WindowDivision

/- End of the public assembly helpers. -/
open WindowDivision Finset
namespace ThreeArcs

variable {N L : ℕ}

def triple (f : Fin N → Fin N → Fin N → ℕ) := ∑ x, ∑ y, ∑ z, f x y z
def row (f : Fin N → Fin N → ℕ) (x : Fin N) := ∑ y, f x y
def col (f : Fin N → Fin N → ℕ) (y : Fin N) := ∑ x, f x y

lemma add3 (f g : Fin N → Fin N → Fin N → ℕ) :
    triple (fun x y z => f x y z + g x y z) = triple f + triple g := by
  simp [triple,sum_add_distrib]

lemma rot (f : Fin N → Fin N → Fin N → ℕ) :
    triple (fun x y z => f y z x) = triple f := by
  unfold triple
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma flip3 (f : Fin N → Fin N → Fin N → ℕ) :
    triple (fun x y z => f x z y) = triple f := by
  exact sum_congr rfl fun _ _ => sum_comm

lemma path {f g : Fin N → Fin N → ℕ} {a b : ℕ}
    (hf : ∀ y, col f y = a) (hg : ∀ y, col g y = b) :
    triple (fun x y z => f x y * g y z) = N*a*b := by
  rw [← rot,← rot]
  unfold triple
  simp only [col] at hf hg
  simp only [← sum_mul,hf,← mul_sum]
  rw [sum_comm]
  simp only [hg,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

def zeroes (f g : Fin N → Fin N → ℕ) :=
  ∑ x, row f x * row g x

lemma fork (f g : Fin N → Fin N → ℕ) :
    triple (fun x y z => f x y * g x z) = zeroes f g := by
  simp only [triple,zeroes,row,← mul_sum,← sum_mul]

def missing (f : Fin N → Fin N → ℕ) (x y : Fin N) := 1 - f x y

lemma directed (p q r s t u : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1)
    (hs : s ≤ 1) (ht : t ≤ 1) (hu : u ≤ 1)
    (h : (s ≤ p ∧ t ≤ q ∧ u ≤ r) ∨ (p ≤ s ∧ q ≤ t ∧ r ≤ u)) :
    2 ≤ (1-p)*(1-s) + (1-q)*(1-t) + (1-r)*(1-u) +
        p*q + q*r + r*p + s*u + u*t + t*s := by
  have h1 (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ a) : (1-a)*(1-b) = 1-a := by
    rcases Nat.eq_zero_or_pos a with h|h
    · have : b = 0 := by omega
      simp [h,this]
    · have : a = 1 := by omega
      simp [this]
  have h2 (a b c : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
      2 ≤ 1-a + (1-b) + (1-c) + a*b + b*c + c*a := by
    interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
  rcases h with ⟨h,h',h''⟩ | ⟨h,h',h''⟩
  · rw [h1 p s hp h,h1 q t hq h',h1 r u hr h'']
    have := h2 p q r hp hq hr
    omega
  · rw [mul_comm (1-p),mul_comm (1-q),mul_comm (1-r),h1 s p hs h,h1 t q ht h',h1 u r hu h'']
    have := h2 s u t hs hu ht
    omega

lemma paths_bound {a b c : ℕ}
    (p q r s t u : Fin N → Fin N → ℕ)
    (hp : ∀ i, col p i = a) (hq : ∀ i, col q i = b) (hr : ∀ i, col r i = c)
    (hs : ∀ i, col s i = a) (ht : ∀ i, col t i = b) (hu : ∀ i, col u i = c)
    (count : ∀ x y z,
      2 ≤ missing p x y * missing s x z + missing q y z * missing t y x +
      missing r z x * missing u z y + p x y * q y z + q y z * r z x + r z x * p x y +
      s x z * u z y + u z y * t y x + t y x * s x z) :
    N*N*N*2 ≤ zeroes (missing p) (missing s) + zeroes (missing q) (missing t) +
        zeroes (missing r) (missing u) + N*a*b + N*b*c + N*c*a +
        N*a*c + N*c*b + N*b*a := by
  have h := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ =>
    sum_le_sum (s := univ) (fun z _ => count x y z)))
  let f := fun x y z => missing q y z * missing t y x
  let g := fun x y z => missing r z x * missing u z y
  have hf : triple f = zeroes (missing q) (missing t) :=
    (rot (fun x y z => missing q x y * missing t x z)).trans (fork _ _)
  have hg : triple g = zeroes (missing r) (missing u) :=
    (rot g).symm.trans (fork _ _)
  have hqr : triple (fun x y z => q y z * r z x) = N*b*c :=
    (rot (fun x y z => q x y * r y z)).trans (path hq hr)
  have hrp : triple (fun x y z => r z x * p x y) = N*c*a :=
    (rot (fun x y z => r z x * p x y)).symm.trans (path hr hp)
  have hsu : triple (fun x y z => s x z * u z y) = N*a*c :=
    (flip3 (fun x y z => s x y * u y z)).trans (path hs hu)
  have hut : triple (fun x y z => u z y * t y x) = N*c*b :=
    (rot (fun x y z => u z y * t y x)).symm.trans
      ((flip3 (fun x y z => u x y * t y z)).trans (path hu ht))
  have hts : triple (fun x y z => t y x * s x z) = N*b*a :=
    (rot (fun x y z => t x z * s z y)).trans
      ((flip3 (fun x y z => t x y * s y z)).trans (path ht hs))
  rw [← fork,← hf,← hg,← path hp hq,← hqr,← hrp,← hsu,← hut,← hts]
  simp only [triple,f,g]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  simpa only [mul_assoc] using h

lemma strict_residual {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hn : 0 < N)
    (B D : Fin N → ℕ) (hB : ∑ i, B i = N*(b+c)) (hD : ∑ i, D i = N*(b+c))
    (hfail : ∀ i, b ≤ B i → c ≤ D i → b*D i + c*B i ≤ B i * D i → False) :
    ∑ i, B i * D i < N*(b+c)^2 := by
  have hstrict (i) (hi : 0 < B i ∨ 0 < D i) : B i * D i < b*D i + c*B i := by
    by_contra! he
    obtain ⟨hBi,hDi⟩ : 0 < B i ∧ 0 < D i := by
      by_cases h : B i = 0
      · rw [h] at he
        have : 0 < D i := by omega
        simp [hb.ne',this.ne'] at he
      by_cases h' : D i = 0
      · rw [h'] at he
        simp [hc.ne',h] at he
      omega
    exact hfail i (Nat.le_of_mul_le_mul_right (by omega : b * D i ≤ B i * D i) hDi)
      (Nat.le_of_mul_le_mul_left (by rw [mul_comm (B i) c];omega : B i * c ≤ B i * D i) hBi) he
  obtain ⟨j,hj⟩ : ∃ j, 0 < B j := by
    by_contra! h
    have hzero : ∑ i, B i = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
    have : 0 < N*(b+c) := by positivity
    omega
  calc
    _ < ∑ i, (b*D i + c*B i) := by
      refine sum_lt_sum ?_ ⟨j,mem_univ _,hstrict j (Or.inl hj)⟩
      intro i _
      by_cases h : 0 < B i ∨ 0 < D i
      · exact (hstrict i h).le
      · simp [show B i = 0 by omega]
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,hB,hD];ring

def link (B : Band L) (x : Fin L) : ℕ := if B.hit x.val then 1 else 0

def around (x y z : Fin L) : Prop :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

lemma earlier {x y z : Fin L} {B : Band L} (hb : B.lo = x.castSucc)
    (h : around x y z) : link B z ≤ link B y := by
  unfold around at h
  by_cases hz : B.hit z.val
  · have hy : B.hit y.val := by
      unfold Band.hit at hz ⊢
      rw [hb,Fin.val_castSucc] at hz ⊢
      split_ifs at * <;> omega
    simp [link,hz,hy]
  · simp [link,hz]

lemma one_triangle {x y z : Fin L} {A B C : Band L}
    (ha : A.lo = x.castSucc) (hb : B.lo = y.castSucc) (hc : C.lo = z.castSucc)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    2 ≤ (1-link A y)*(1-link A z) + (1-link B z)*(1-link B x) +
      (1-link C x)*(1-link C y) + link A y * link B z + link B z * link C x +
      link C x * link A y + link A z * link C y + link C y * link B x + link B x * link A z := by
  have hle (b : Band L) (i : Fin L) : link b i ≤ 1 := by unfold link;split <;> decide
  refine directed _ _ _ _ _ _ (hle _ _) (hle _ _) (hle _ _) (hle _ _) (hle _ _) (hle _ _) ?_
  by_cases h : around x y z
  · exact Or.inl ⟨earlier ha h,earlier hb (by unfold around at *;tauto),
      earlier hc (by unfold around at *;tauto)⟩
  · exact Or.inr ⟨earlier ha (by unfold around at *;omega),earlier hb (by unfold around at *;omega),
      earlier hc (by unfold around at *;omega)⟩

lemma cover_count [NeZero N] {k : ℕ} (hk : k < N) (d : Fin N)
    (B : Fin N → Band L) (x : Fin L)
    (he : ∀ t, (B t).hit x.val ↔ ∃ j < k, t + 1 + Fin.ofNat N j = d) :
    ∑ t, link (B t) x = k := by
  let f (j : ℕ) := d - Fin.ofNat N j - 1
  have hi : Set.InjOn f (↑(range k)) := by
    intro i h j h' eq
    have ee : Fin.ofNat N i = Fin.ofNat N j := sub_right_injective (sub_left_injective eq)
    have hh := congrArg Fin.val ee
    change i % N = j % N at hh
    rwa [Nat.mod_eq_of_lt ((mem_range.mp h).trans hk),Nat.mod_eq_of_lt ((mem_range.mp h').trans hk)] at hh
  have hset : (univ.filter fun t => (B t).hit x.val) = (range k).image f := by
    ext t
    simp only [mem_filter,mem_univ,true_and,he,mem_image,mem_range]
    exact exists_congr fun j => and_congr_right fun _ => by
      dsimp [f]
      rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,eq_comm]
  unfold link
  rw [← sum_filter,hset,sum_const,card_image_of_injOn hi,card_range]
  simp

lemma remaining (f : Fin N → Fin N → ℕ) (a b c : ℕ) (hsum : a+b+c=N)
    (h : ∀ y, col f y = a) (h1 : ∀ x y, f x y ≤ 1) :
    ∑ x, row (missing f) x = N*(b+c) := by
  unfold row
  rw [sum_comm]
  have hval (y : Fin N) : (∑ x, missing f x y) = b+c := by
    have eq : (∑ x, missing f x y) + col f y = N := by
      unfold col
      rw [← sum_add_distrib]
      simp [missing,Nat.sub_add_cancel (h1 _ _)]
    rw [h] at eq
    omega
  simp [hval]

lemma row_rem {A : Finset (Fin L)} (hc : A.card = N) (B : Fin N → Band L)
    (x : Fin N) :
    row (missing (fun i j => link (B i) (A.orderEmbOfFin hc j))) x =
      N - (A.filter (fun y => (B x).hit y.val)).card := by
  let e := A.orderEmbOfFin hc
  have eq : (A.filter (fun y => (B x).hit y.val)).card =
      (univ.filter fun j => (B x).hit (e j).val).card := by
    conv_lhs => arg 1;arg 2;rw [← A.map_orderEmbOfFin_univ hc]
    rw [filter_map,card_map]
    rfl
  rw [eq]
  have h : row (missing (fun i j => link (B i) (e j))) x +
      (univ.filter fun j => (B x).hit (e j).val).card = N := by
    have hf : (univ.filter fun j => (B x).hit (e j).val).card =
        ∑ j, link (B x) (e j) := by simp [link]
    rw [hf,row,← sum_add_distrib]
    have H (j : Fin N) : link (B x) (e j) ≤ 1 := by unfold link;split <;> decide
    simp [missing,Nat.sub_add_cancel (H _)]
  exact Nat.eq_sub_of_add_eq h

lemma global {w : Fin L → Fin 3} {a : Fin 3 → ℕ} (hn : 0 < N)
    (bal : ∀ i, (pop w i).card = N) (ha : ∀ i, 0 < a i) (sumA : ∑ i, a i = N) :
    Fits w a := by
  classical
  let : NeZero N := ⟨hn.ne'⟩
  have hadd (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      a i + a j + a k = N := by
    rw [← sumA,Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (simp <;> omega)
  have ht : ∀ i, a i < N := by
    intro i
    have h := ha 0
    have h' := ha 1
    have h'' := ha 2
    rw [Fin.sum_univ_three] at sumA
    fin_cases i <;> simp <;> omega
  let e (i : Fin 3) := (pop w i).orderEmbOfFin (bal i)
  have ei (i : Fin 3) (x : Fin N) : w (e i x) = i :=
    (mem_filter.mp ((pop w i).orderEmbOfFin_mem (bal i) x)).2
  have eneq (i j : Fin 3) (h : i ≠ j) (x y : Fin N) : e i x ≠ e j y :=
    fun he => h ((ei i x).symm.trans ((congrArg w he).trans (ei j y)))
  have arcs (i : Fin 3) (x : Fin N) :
      ∃ b : Band L, b.lo = (e i x).castSucc ∧ losses w b i = a i + 1 ∧
      ∀ y ∉ pop w i, b.hit y.val ↔
        ∃ j < a i, x + 1 + Fin.ofNat N j = Fin.ofNat N (before (pop w i) y) := by
    obtain ⟨b,hb,hu,hc⟩ := make_band (pop w i) (bal i) (x+1) (a i) (ht i)
    exact ⟨b,by simpa [e] using hb,hu,hc⟩
  choose B start loss hit using arcs
  let E (i j : Fin 3) (x y : Fin N) := link (B i x) (e j y)
  have cols (i j : Fin 3) (h : i ≠ j) (y : Fin N) : col (E i j) y = a i := by
    have hnm : e j y ∉ pop w i := fun he => h ((mem_filter.mp he).2.symm.trans (ei j y))
    exact cover_count (ht i) _ (B i) (e j y) (fun x => hit i x _ hnm)
  have small (i j : Fin 3) (x y : Fin N) : E i j x y ≤ 1 := by
    unfold E link
    split <;> decide
  by_contra hfail
  have upper (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      zeroes (missing (E i j)) (missing (E i k)) < N*(a j + a k)^2 := by
    have he := hadd i j k hij hik hjk
    refine strict_residual (ha j) (ha k) hn _ _
      (remaining _ _ _ _ he (cols i j hij) (small i j))
      (remaining _ _ _ _ he (cols i k hik) (small i k)) ?_
    intro x
    have eq (r : Fin 3) : row (missing (E i r)) x = N - losses w (B i x) r :=
      row_rem (bal r) (B i) x
    rw [eq,eq]
    exact fun hv hz hf => hfail (finish w a bal (B i x) i j k hij hik hjk
      (by rw [loss];omega) hv hz hf)
  have lower := paths_bound (E 0 1) (E 1 2) (E 2 0) (E 0 2) (E 1 0) (E 2 1)
    (cols 0 1 (by decide)) (cols 1 2 (by decide)) (cols 2 0 (by decide))
    (cols 0 2 (by decide)) (cols 1 0 (by decide)) (cols 2 1 (by decide))
    (fun x y z => one_triangle (start 0 x) (start 1 y) (start 2 z)
      (eneq 0 1 (by decide) x y) (eneq 1 2 (by decide) y z) (eneq 2 0 (by decide) z x))
  have equality : N*(a 1+a 2)^2 + N*(a 2+a 0)^2 + N*(a 0+a 1)^2 +
      N*a 0*a 1 + N*a 1*a 2 + N*a 2*a 0 + N*a 0*a 2 + N*a 2*a 1 + N*a 1*a 0 =
      N*N*N*2 := by
    rw [← hadd 0 1 2 (by decide) (by decide) (by decide)]
    ring
  have h0 := upper 0 1 2 (by decide) (by decide) (by decide)
  have h1 := upper 1 2 0 (by decide) (by decide) (by decide)
  have h2 := upper 2 0 1 (by decide) (by decide) (by decide)
  omega

end ThreeArcs

theorem OMA.solution : OMA.R_arxiv_1909_07141_R1_H1_R1_H1_R1.H1 := by
  intro N L w hn cnt bal a hsum large _
  have balanced (i : Fin 3) : (pop w i).card = N := by
    simpa [cnt,pop,Fin.is_lt] using bal i
  have pos (i : Fin 3) : 0 < a i := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    have := large i
    simp [h0] at this
  obtain ⟨q,o,hq,h₀,h₅,ha⟩ := ThreeArcs.global hn balanced pos hsum
  exact ⟨q,o,hq,h₀,h₅,fun i => by simpa only [pref_pop,cnt] using ha i⟩
