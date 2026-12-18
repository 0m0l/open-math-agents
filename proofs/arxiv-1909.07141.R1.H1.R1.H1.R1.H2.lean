import OMAReductions.R_arxiv_1909_07141_R1_H1_R1_H1_R1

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
    ∃ b : Band L, (A.filter (fun x ↦ b.hit x.val)).card = k+1 ∧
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
  refine ⟨b, ?_, ?_⟩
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
  obtain ⟨b, hA, Hb⟩ := make_band A rfl s (p-1) (by omega)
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

lemma common_bound {p q A D : ℕ} (hA : p+q ≤ A) (hD : p+q ≤ D) :
    p*D + q*A ≤ A*D := by
  rcases le_total A D with h|h
  · calc
      _ ≤ p*D+q*D := Nat.add_le_add_left (Nat.mul_le_mul_left q h) _
      _ = (p+q)*D := (Nat.add_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hA
  · calc
      _ ≤ p*A+q*A := Nat.add_le_add_right (Nat.mul_le_mul_left p h) _
      _ = (p+q)*A := (Nat.add_mul ..).symm
      _ ≤ D*A := Nat.mul_le_mul_right _ hD
      _ = _ := Nat.mul_comm ..

lemma admissible {L N} (w : Fin L → Fin 3) (a : Fin 3 → ℕ) (bal : ∀ i, (pop w i).card = N)
    (b : Band L) (u v z : Fin 3) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hsum : a u + a v + a z = N) (hu : losses w b u = a u)
    (hadm : (a v * (N-losses w b z) + a z * (N-losses w b v) ≤
      (N-losses w b v) * (N-losses w b z) ∧ a v ≤ N-losses w b v ∧ a z ≤ N-losses w b z) ∨
        (a u = a v ∧ losses w b z ≤ a u)) : Fits w a := by
  rcases hadm with ⟨hf,hv,hz⟩ | ⟨he, hz⟩
  · exact finish w a bal b u v z huv huz hvz hu.ge hv hz hf
  · -- With equal demands the entire first interval can go to either of the two colors.
    by_cases hv : a v ≤ losses w b v
    · apply finish w a bal b v u z huv.symm hvz huz hv (by omega) (by omega)
      exact common_bound (by omega) (by omega)
    · apply finish w a bal b u v z huv huz hvz hu.ge (by omega) (by omega)
      exact common_bound (by omega) (by omega)

lemma pref_pop {L} (w : Fin L → Fin 3) (i : Fin 3) (j : Fin (L+1)) :
    pref (pop w i) j = (univ.filter fun h : Fin L ↦ h.val < j.val ∧ w h = i).card := by
  simp only [pref, pop, filter_filter, and_comm]

end WindowDivision

open WindowDivision

theorem OMA.solution : OMA.R_arxiv_1909_07141_R1_H1_R1_H1_R1.H2 := by
  intro N L inst w cnt bal a hsum u v z huv huz hvz rank gaps hwin
  classical
  obtain ⟨s, hs⟩ := hwin
  let loss (i : Fin 3) := ∑ j ∈ Finset.range (a u-1), gaps i (s+Fin.ofNat N j)
  have balanced (i : Fin 3) : (pop w i).card = N := by
    simpa [cnt, pop, Fin.is_lt] using bal i
  have ht : a u + a v + a z = N := by
    rw [← hsum, Fin.sum_univ_three]
    fin_cases u <;> fin_cases v <;> fin_cases z <;> first | contradiction | (simp <;> omega)
  have extracted : ∃ b : Band L, losses w b u = a u ∧ losses w b v = loss v ∧
      losses w b z = loss z := by
    by_cases hzero : a u = 0
    · exact ⟨Band.empty L, by simp [losses, Band.empty, Band.hit, hzero],
        by simp [losses, loss, Band.empty, Band.hit, hzero],
        by simp [losses, loss, Band.empty, Band.hit, hzero]⟩
    · have hk : a u-1 < N := by omega
      obtain ⟨b,hb,hw⟩ := make_band (pop w u) (balanced u) s (a u-1) hk
      have foreign (i : Fin 3) (hi : u ≠ i) : losses w b i = loss i := by
        have eqrank (x : Fin L) : Fin.ofNat N (before (pop w u) x) = rank x := by
          change Fin.ofNat N (pref (pop w u) x.castSucc) = _
          rw [pref_pop]
        have hn (x : Fin L) (hx : x ∈ pop w i) : x ∉ pop w u := by
          simp only [pop, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact fun H ↦ hi (H.symm.trans hx)
        have H := band_count (pop w u) (pop w i) b s (a u-1) hk.le
          (fun x hx ↦ hw x (hn x hx))
        simp_rw [eqrank] at H
        simpa only [losses, loss, gaps, pop] using H
      exact ⟨b, hb.trans (by omega), foreign v huv, foreign z huz⟩
  obtain ⟨b,hu,hv,hz⟩ := extracted
  have fits := admissible w a balanced b u v z huv huz hvz ht hu (by rwa [hv,hz])
  obtain ⟨q,o,hq,h₀,h₅,ha⟩ := fits
  exact ⟨q,o,hq,h₀,h₅,fun i ↦ by simpa only [pref_pop, cnt] using ha i⟩

