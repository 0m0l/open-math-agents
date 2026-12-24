import OMAStatements.S_arxiv_2404_03851
namespace OMA.CMPP
noncomputable section
open Classical BigOperators
inductive Family where
  | typeA
  | typeD
  deriving DecidableEq
def rowGap (kind : Family) (n : ℕ) : ℕ :=
  if kind = .typeA then 2 * n - 1 else 2 * n - 2
def Zaa {n : ℕ} (k : Fin (n + 1) → ℕ) : ℕ := ∑ i, k i
def Zab {n : ℕ} (k : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), k j
def Zac {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ)
    (r : Fin (rowGap kind n + 1)) : ℕ :=
  if r.val = 0 then k 0
  else if kind = .typeD ∧ r.val = rowGap kind n then k (Fin.last n)
  else if h : r.val % 2 = 1 ∧ (r.val + 1) / 2 < n + 1 then
    k ⟨(r.val + 1) / 2, h.2⟩
  else 0
abbrev Cell (d : ℕ) := Fin (d + 1) × ℤ
abbrev Zad (d : ℕ) := ℤ × Fin (d + 1)
def Zae {d : ℕ} (c : Cell d) : Prop :=
  -1 ≤ c.2 ∧ c.2 % 2 = (c.1.val : ℤ) % 2
def path {d : ℕ} (p : Fin (d + 1) → ℤ) : Prop :=
  (∀ r, Zae (r, p r)) ∧
    ∀ r s, r.val + 1 = s.val → |p r - p s| = 1
def Zaf {d : ℕ} (c : Cell d) : Zad d :=
  ((c.2 - c.1.val - 2) / 2, c.1)
def Zag {d : ℕ} (i : Zad d) : ℤ := i.1 + i.2.val
def cellOf {d : ℕ} (i : Zad d) : Cell d := (i.2, i.1 + Zag i + 2)
def within {d : ℕ} (i j : Zad d) : Prop :=
  j.1 ≤ i.1 ∧ Zag i ≤ Zag j
def nested {d : ℕ} (s : Finset (Zad d)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, within i j ∨ within j i
theorem Zah {d : ℕ} (i : Zad d) : Zaf (cellOf i) = i := by
  rcases i with ⟨a, r⟩
  simp only [Zaf, cellOf, Zag, Prod.mk.injEq, and_true]
  omega
theorem Zai {d : ℕ} (c : Cell d) (hc : Zae c) :
    cellOf (Zaf c) = c := by
  rcases c with ⟨r, j⟩
  simp only [Zae] at hc
  simp only [cellOf, Zaf, Zag, Prod.mk.injEq, true_and]
  omega
theorem Zaj {d : ℕ} (a b : Cell d) (ha : Zae a) (hb : Zae b) :
    (within (Zaf a) (Zaf b) ∨ within (Zaf b) (Zaf a)) ↔
      |a.2 - b.2| ≤ |(a.1.val : ℤ) - b.1.val| := by
  simp only [Zae] at ha hb
  simp only [within, Zaf, Zag]
  rcases le_total a.2 b.2 with hj | hj <;> rcases le_total a.1.val b.1.val with hr | hr
  · rw [abs_of_nonpos (by omega : a.2 - b.2 ≤ 0),
      abs_of_nonpos (by omega : (a.1.val : ℤ) - b.1.val ≤ 0)]
    omega
  · rw [abs_of_nonpos (by omega : a.2 - b.2 ≤ 0),
      abs_of_nonneg (by omega : 0 ≤ (a.1.val : ℤ) - b.1.val)]
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ a.2 - b.2),
      abs_of_nonpos (by omega : (a.1.val : ℤ) - b.1.val ≤ 0)]
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ a.2 - b.2),
      abs_of_nonneg (by omega : 0 ≤ (a.1.val : ℤ) - b.1.val)]
    omega
theorem Zak {d : ℕ} {p : Fin (d + 1) → ℤ} (hp : path p)
    (r s : Fin (d + 1)) : |p r - p s| ≤ |(r.val : ℤ) - s.val| := by
  have forward (m : ℕ) (r s : Fin (d + 1)) (hs : s.val = m) (hle : r.val ≤ s.val) :
      |p r - p s| ≤ (s.val : ℤ) - r.val := by
    induction m generalizing r s with
    | zero =>
      have he : r = s := Fin.ext (by omega)
      simp [he]
    | succ m ih =>
      by_cases he : r = s
      · simp [he]
      let t : Fin (d + 1) := ⟨m, by have := s.isLt; omega⟩
      have hne : r.val ≠ s.val := fun h => he (Fin.ext h)
      have hrt : r.val ≤ t.val := by dsimp [t]; omega
      have ht : t.val + 1 = s.val := by dsimp [t]; omega
      calc
        |p r - p s| = |p r - p t + (p t - p s)| := by
          congr 1
          ring
        _ ≤ |p r - p t| + |p t - p s| := abs_add_le _ _
        _ ≤ (s.val : ℤ) - r.val := by
          have hi := ih r t rfl hrt
          rw [hp.2 t s ht]
          omega
  rcases le_total r.val s.val with h | h
  · rw [abs_of_nonpos (by omega : (r.val : ℤ) - s.val ≤ 0)]
    have := forward s.val r s rfl h
    omega
  · rw [abs_sub_comm (p r) (p s), abs_of_nonneg (by omega : 0 ≤ (r.val : ℤ) - s.val)]
    exact forward r.val s r rfl h
theorem Zal {d : ℕ} (cells : Finset (Cell d))
    (ha : ∀ c ∈ cells, Zae c)
    (hc : ∀ a ∈ cells, ∀ b ∈ cells, |a.2 - b.2| ≤ |(a.1.val : ℤ) - b.1.val|) :
    ∃ p, path p ∧ ∀ c ∈ cells, p c.1 = c.2 := by
  by_cases hnon : cells.Nonempty
  · let upper (r : Fin (d + 1)) (c : Cell d) := c.2 + |(r.val : ℤ) - c.1.val|
    let p (r : Fin (d + 1)) := (cells.image (upper r)).min' (hnon.image _)
    have below (r : Fin (d + 1)) (c : Cell d) (hmem : c ∈ cells) : p r ≤ upper r c :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    have attains (r : Fin (d + 1)) : ∃ c ∈ cells, upper r c = p r :=
      Finset.mem_image.mp (Finset.min'_mem _ (hnon.image _))
    have par (r : Fin (d + 1)) : Zae (r, p r) := by
      obtain ⟨c, hm, hp⟩ := attains r
      have h := ha c hm
      simp only [Zae] at h ⊢
      rw [← hp]
      dsimp only [upper]
      rcases le_total c.1.val r.val with hl | hl
      · rw [abs_of_nonneg (by omega : 0 ≤ (r.val : ℤ) - c.1.val)]
        omega
      · rw [abs_of_nonpos (by omega : (r.val : ℤ) - c.1.val ≤ 0)]
        omega
    refine ⟨p, ⟨par, ?_⟩, ?_⟩
    · intro r s hrs
      have move (c : Cell d) : |upper r c - upper s c| ≤ 1 := by
        dsimp only [upper]
        rw [abs_le]
        by_cases hle : c.1.val ≤ r.val
        · rw [abs_of_nonneg (by omega : 0 ≤ (r.val : ℤ) - c.1.val),
            abs_of_nonneg (by omega : 0 ≤ (s.val : ℤ) - c.1.val)]
          omega
        · rw [abs_of_nonpos (by omega : (r.val : ℤ) - c.1.val ≤ 0),
            abs_of_nonpos (by omega : (s.val : ℤ) - c.1.val ≤ 0)]
          omega
      obtain ⟨a, ha', heqa⟩ := attains r
      obtain ⟨b, hb', heqb⟩ := attains s
      have har := below s a ha'
      have hbr := below r b hb'
      have had := (abs_le.mp (move a)).1
      have hbd := (abs_le.mp (move b)).2
      have hpr := (par r).2
      have hps := (par s).2
      change (p r) % 2 = (r.val : ℤ) % 2 at hpr
      change (p s) % 2 = (s.val : ℤ) % 2 at hps
      rcases le_total (p r) (p s) with hle | hle
      · rw [abs_of_nonpos (by omega : p r - p s ≤ 0)]
        omega
      · rw [abs_of_nonneg (by omega : 0 ≤ p r - p s)]
        omega
    · intro c hm
      have hh := below c.1 c hm
      have hupper : upper c.1 c = c.2 := by simp [upper]
      rw [hupper] at hh
      obtain ⟨b, hb, hp⟩ := attains c.1
      have hdiff := (abs_le.mp (hc c hm b hb)).2
      have hge : c.2 ≤ upper c.1 b := by
        dsimp only [upper]
        omega
      exact le_antisymm hh (hp ▸ hge)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hnon
    refine ⟨fun r => (r.val : ℤ), ⟨fun r => ⟨?_, rfl⟩, ?_⟩, ?_⟩
    · change -1 ≤ (r.val : ℤ)
      omega
    · intro r s hrs
      rw [abs_of_nonpos (by omega : (r.val : ℤ) - s.val ≤ 0)]
      omega
    · simp [hempty]
theorem Zam {d H : ℕ} (entry : Cell d → ℕ) :
    (∀ p, path p → (∑ r, entry (r, p r)) ≤ H) ↔
      ∀ s : Finset (Zad d), nested s → (∀ i ∈ s, Zae (cellOf i)) →
        (∑ i ∈ s, entry (cellOf i)) ≤ H := by
  have sum_on_path (p : Fin (d + 1) → ℤ) (hp : path p) :
      (∑ x ∈ Finset.univ.image (fun r => Zaf (r, p r)), entry (cellOf x)) =
        ∑ r, entry (r, p r) := by
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun r _ => congrArg entry (Zai _ (hp.1 r)))
    · intro r _ s _ hrs
      exact congrArg Prod.snd hrs
  constructor
  · intro h s hn ha
    let cells := s.image cellOf
    have ha' : ∀ c ∈ cells, Zae c := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact ha i hi
    have hc : ∀ a ∈ cells, ∀ b ∈ cells, |a.2 - b.2| ≤ |(a.1.val : ℤ) - b.1.val| := by
      intro a ha₁ b hb₁
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb₁
      apply (Zaj _ _ (ha i hi) (ha j hj)).1
      simpa only [Zah] using hn i hi j hj
    obtain ⟨p, hp, he⟩ := Zal cells ha' hc
    have hsub : s ⊆ Finset.univ.image (fun r => Zaf (r, p r)) := by
      intro i hi
      have hpi := he (cellOf i) (Finset.mem_image_of_mem cellOf hi)
      refine Finset.mem_image.mpr ⟨(cellOf i).1, Finset.mem_univ _, ?_⟩
      rw [hpi]
      exact Zah i
    calc
      (∑ i ∈ s, entry (cellOf i)) ≤
          ∑ i ∈ Finset.univ.image (fun r => Zaf (r, p r)), entry (cellOf i) :=
        Finset.sum_le_sum_of_subset hsub
      _ = ∑ r, entry (r, p r) := sum_on_path p hp
      _ ≤ H := h p hp
  · intro h p hp
    rw [← sum_on_path p hp]
    apply h
    · intro i hi j hj
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hj
      exact (Zaj _ _ (hp.1 r) (hp.1 s)).2 (Zak hp r s)
    · intro i hi
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
      rw [Zai _ (hp.1 r)]
      exact hp.1 r
abbrev Zan (d N : ℕ) := Fin (d + 1) → Fin N → Fin (N + 1)
def weight {d N : ℕ} (f : Zan d N) : ℕ :=
  ∑ r, ∑ j, (j.val + 1) * (f r j).val
def Zao {d N : ℕ} (boundary : Fin (d + 1) → ℕ) (f : Zan d N)
    (c : Cell d) : ℕ :=
  if c.2 ≤ 0 then boundary c.1
  else if h : c.2.toNat - 1 < N then (f c.1 ⟨c.2.toNat - 1, h⟩).val
  else 0
def Zap {d N : ℕ} (H : ℕ) (boundary : Fin (d + 1) → ℕ) (f : Zan d N) : Prop :=
  weight f = N ∧ (∀ r j, r.val % 2 ≠ (j.val + 1) % 2 → (f r j).val = 0) ∧
    ∀ p, path p → (∑ r, Zao boundary f (r, p r)) ≤ H
def Zaq {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ) (N : ℕ) : ℕ :=
  Nat.card {f : Zan (rowGap kind n) N // Zap (Zaa k) (Zac kind k) f}
theorem Zar {n : ℕ} (hn : 0 < n) (k : Fin (n + 1) → ℕ) (N : ℕ) :
    Nat.card {f : OMA.S_arxiv_2404_03851.Frequencies n N //
                 OMA.S_arxiv_2404_03851.IsAdmissible k f} = Zaq .typeA k N := by
  let d := rowGap .typeA n
  have hd : 2 * n = d + 1 := by dsimp [d, rowGap]; omega
  let e : Fin (2 * n) ≃ Fin (d + 1) := finCongr hd
  have ve (r : Fin (2 * n)) : (e r).val = r.val := rfl
  have vi (r : Fin (d + 1)) : (e.symm r).val = r.val := rfl
  let color (r : Fin (d + 1)) : Fin n := ⟨r.val / 2, by have := (e.symm r).isLt; rw [vi] at this; omega⟩
  let row (c : Fin n) (p : Fin 2) : Fin (d + 1) := ⟨2 * c.val + p.val, by
    rw [← hd]
    have := c.isLt
    have := p.isLt
    omega⟩
  let bit (j : Fin N) : Fin 2 := ⟨(j.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  have hcolor (c : Fin n) (p : Fin 2) : color (row c p) = c := by
    apply Fin.ext
    have := p.isLt
    change (2 * c.val + p.val) / 2 = c.val
    omega
  have hrow (c : Fin n) (p : Fin 2) : (row c p).val % 2 = p.val := by
    have := p.isLt
    change (2 * c.val + p.val) % 2 = p.val
    omega
  let erows : Fin n × Fin 2 ≃ Fin (d + 1) :=
    { toFun := fun cp => row cp.1 cp.2
      invFun := fun r => (color r, ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun cp => Prod.ext (hcolor cp.1 cp.2) (Fin.ext (hrow cp.1 cp.2))
      right_inv := fun r => Fin.ext (by change 2 * (r.val / 2) + r.val % 2 = r.val; omega) }
  let expand (f : OMA.S_arxiv_2404_03851.Frequencies n N) : Zan d N := fun r j =>
    if r.val % 2 = (j.val + 1) % 2 then f (color r) j else 0
  let contract (f : Zan d N) : OMA.S_arxiv_2404_03851.Frequencies n N := fun c j =>
    f (row c (bit j)) j
  have hweight (f : OMA.S_arxiv_2404_03851.Frequencies n N) :
      weight (expand f) = ∑ c, ∑ j : Fin N, (j.val + 1) * (f c j).val := by
    calc
      _ = ∑ cp : Fin n × Fin 2, ∑ j : Fin N, (j.val + 1) * (expand f (row cp.1 cp.2) j).val := by
        apply Fintype.sum_equiv erows.symm
        intro r
        change (∑ j : Fin N, (j.val + 1) * (expand f r j).val) =
          ∑ j : Fin N, (j.val + 1) * (expand f (erows (erows.symm r)) j).val
        rw [erows.apply_symm_apply]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_eq_single (bit j)]
        · simp [expand, hrow, hcolor, bit]
        · intro p _ hp
          have hne : p.val ≠ (j.val + 1) % 2 := fun h => hp (Fin.ext h)
          simp [expand, hrow, hne]
        · simp
  have hentry (f : OMA.S_arxiv_2404_03851.Frequencies n N) (r : Fin (2 * n)) (j : ℤ)
      (hj : Zae (e r, j)) :
      Zao (Zac .typeA k) (expand f) (e r, j) =
        OMA.S_arxiv_2404_03851.entry k f r j := by
    have hp : j % 2 = (r.val : ℤ) % 2 := hj.2
    have hx : -1 ≤ j := hj.1
    rcases (show j = -1 ∨ j = 0 ∨ 0 < j by omega) with rfl | rfl | hpos
    · have ho : r.val % 2 = 1 := by omega
      have hnz : r.val ≠ 0 := by omega
      have hsize : (r.val + 1) / 2 < n + 1 := by have := r.isLt; omega
      simp [Zao, OMA.S_arxiv_2404_03851.entry, Zac, ve, ho, hnz, hsize]
      congr 1
      apply Fin.ext
      change (r.val + 1) / 2 = r.val / 2 + 1
      omega
    · have he : r.val % 2 = 0 := by omega
      have hzero : r.val = 0 ↔ r.val / 2 = 0 := by omega
      simp [Zao, OMA.S_arxiv_2404_03851.entry, Zac, ve, he, hzero]
    · have hsize : j.toNat - 1 < N ↔ j.toNat ≤ N := by omega
      have hpar : r.val % 2 = (j.toNat - 1 + 1) % 2 := by omega
      simp only [Zao, OMA.S_arxiv_2404_03851.entry, not_le_of_gt hpos, if_false,
        show j ≠ -1 by omega, show j ≠ 0 by omega, hpos, true_and, hsize]
      split_ifs
      · simp [expand, ve, hpar, color]
      · rfl
  have hsum (f : OMA.S_arxiv_2404_03851.Frequencies n N) (p : Fin (d + 1) → ℤ) (hp : path p) :
      (∑ r, OMA.S_arxiv_2404_03851.entry k f r (p (e r))) =
        ∑ r, Zao (Zac .typeA k) (expand f) (r, p r) :=
    Fintype.sum_equiv e _ _ (fun r => (hentry f r (p (e r)) (hp.1 (e r))).symm)
  have hmatch (f : OMA.S_arxiv_2404_03851.Frequencies n N) :
      OMA.S_arxiv_2404_03851.IsAdmissible k f ↔ Zap (Zaa k) (Zac .typeA k) (expand f) := by
    constructor
    · rintro ⟨hw, hpaths⟩
      refine ⟨(hweight f).trans hw, fun r j hne => by simp [expand, hne], ?_⟩
      intro p hp
      rw [← hsum f p hp]
      exact hpaths (p ∘ e) (fun r => hp.1 (e r)) (fun r s hrs => hp.2 (e r) (e s) hrs)
    · rintro ⟨hw, _, hpaths⟩
      refine ⟨(hweight f).symm.trans hw, ?_⟩
      intro p hp hstep
      let q := p ∘ e.symm
      have hq : path q := ⟨fun r => hp (e.symm r), fun r s hrs => hstep (e.symm r) (e.symm s) hrs⟩
      have heq := hsum f q hq
      simp only [q, Function.comp_apply, e.symm_apply_apply] at heq
      rw [heq]
      exact hpaths q hq
  have hleft (f : OMA.S_arxiv_2404_03851.Frequencies n N) : contract (expand f) = f := by
    funext c j
    simp [contract, expand, hrow, hcolor, bit]
  have hright (f : Zan d N)
      (hf : ∀ r j, r.val % 2 ≠ (j.val + 1) % 2 → (f r j).val = 0) : expand (contract f) = f := by
    funext r j
    by_cases hj : r.val % 2 = (j.val + 1) % 2
    · have hr : row (color r) (bit j) = r := by
        apply Fin.ext
        change 2 * (r.val / 2) + (j.val + 1) % 2 = r.val
        omega
      simp [expand, contract, hj, hr]
    · apply Fin.ext
      simp [expand, hj, hf r j hj]
  apply Nat.card_congr
  exact
    { toFun := fun f => ⟨expand f.val, (hmatch f.val).mp f.prop⟩
      invFun := fun f => ⟨contract f.val, (hmatch _).mpr ((hright f.val f.prop.2.1).symm ▸ f.prop)⟩
      left_inv := fun f => Subtype.ext (hleft f.val)
      right_inv := fun f => Subtype.ext (hright f.val f.prop.2.1) }
abbrev Zas := LaurentSeries ℚ
def scale (d : ℕ) : ℕ := 24 * d
def qInt (s : ℕ) (e : ℤ) : Zas := HahnSeries.single ((s : ℤ) * e) 1
theorem Zat (s : ℕ) : qInt s 0 = 1 := by
  simp [qInt, HahnSeries.single_zero_one]
theorem Zau (s : ℕ) (e f : ℤ) : qInt s (e + f) = qInt s e * qInt s f := by
  simp [qInt, HahnSeries.single_mul_single, mul_add]
theorem Zav (s : ℕ) (e : ℤ) :
    (qInt s e).orderTop = (((s : ℤ) * e : ℤ) : WithTop ℤ) := by
  exact HahnSeries.orderTop_single one_ne_zero
theorem Zaw (s : ℕ) (e : ℤ) : qInt s e ≠ 0 := by
  intro he
  have h := Zav s e
  rw [he, HahnSeries.orderTop_zero] at h
  exact WithTop.top_ne_coe h
theorem Zax (s : ℕ) (e : ℤ) (n : ℕ) : (qInt s e) ^ n = qInt s (e * n) := by
  induction n with
  | zero => simp [Zat]
  | succ n ih => rw [pow_succ, ih, ← Zau, Nat.cast_succ, mul_add, mul_one]
theorem Zay {s : ℕ} (hs : 0 < s) {e : ℤ} (he : 0 < e) :
    (1 - qInt s e).orderTop = 0 := by
  rw [HahnSeries.orderTop_sub, HahnSeries.orderTop_one]
  rw [HahnSeries.orderTop_one, Zav]
  exact_mod_cast mul_pos (Int.natCast_pos.mpr hs) he
theorem Zaz {s : ℕ} (hs : 0 < s) {e : ℤ} (he : 0 < e) :
    1 - qInt s e ≠ 0 := by
  intro h
  simpa [h] using Zay hs he
theorem ZaA {f : Zas} (h : f.orderTop = 0) : (f⁻¹).orderTop = 0 := by
  have hf : f ≠ 0 := by
    intro hzero
    rw [hzero, HahnSeries.orderTop_zero] at h
    exact WithTop.top_ne_coe h
  calc
    (f⁻¹).orderTop = f.orderTop + (f⁻¹).orderTop := by rw [h, zero_add]
    _ = (f * f⁻¹).orderTop := (HahnSeries.orderTop_mul f f⁻¹).symm
    _ = 0 := by rw [mul_inv_cancel₀ hf, HahnSeries.orderTop_one]
theorem ZaB {f : Zas} (h : f.orderTop = 0) (j : ℕ) : (f ^ j).orderTop = 0 := by
  induction j with
  | zero => rw [pow_zero, HahnSeries.orderTop_one]
  | succ j ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, h, zero_add]
theorem ZaC {ι : Type} (S : Finset ι) (f : ι → Zas) (a : WithTop ℤ)
    (h : ∀ i ∈ S, a ≤ (f i).orderTop) : a ≤ (∑ i ∈ S, f i).orderTop := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (le_min (h i (Finset.mem_insert_self _ _)) (ih ?_))
      HahnSeries.min_orderTop_le_orderTop_add
    exact fun t ht => h t (Finset.mem_insert_of_mem ht)
def qRat (s : ℕ) (e : ℚ) : Zas := HahnSeries.single ⌊(s : ℚ) * e⌋ 1
def ZaD {R : Type} [CommRing R] (factor : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun N => PowerSeries.coeff N (∏ j ∈ Finset.range (N + 1), factor j)
def ZaE (s a step M : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (a + step * j)))
def ZaF (s a step : ℕ) : PowerSeries ℚ :=
  ZaD (fun j => 1 - PowerSeries.X ^ (s * (a + step * j)))
def ZaG (s a step : ℕ) : Zas :=
  (ZaF s a step : PowerSeries ℚ)
theorem ZaH {n k : ℕ} (h : n < k) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (f * (1 - PowerSeries.X ^ k)) = PowerSeries.coeff n f := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (not_le.mpr h), sub_zero]
theorem ZaI {s a step n M : ℕ} (hs : 0 < s) (hstep : 0 < step)
    (hM : n + 1 ≤ M) :
    PowerSeries.coeff n (ZaE s a step M) = PowerSeries.coeff n (ZaF s a step) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases h : n + 1 ≤ M
    · have hh : n < s * (a + step * M) := by
        have h₁ := Nat.le_mul_of_pos_left M hstep
        have h₂ := Nat.le_mul_of_pos_left (a + step * M) hs
        omega
      rw [show ZaE s a step (M + 1) = ZaE s a step M *
          (1 - PowerSeries.X ^ (s * (a + step * M))) from Finset.prod_range_succ _ _,
        ZaH hh, ih h]
    · have h' : M = n := by omega
      subst M
      simp only [ZaF, ZaD, PowerSeries.coeff_mk, ZaE]
theorem ZaJ {s a step : ℕ} (hs : 0 < s) (hstep : 0 < step) :
    ZaF s a step = (1 - PowerSeries.X ^ (s * a)) * ZaF s (a + step) step := by
  have hsplit (M : ℕ) : ZaE s a step (M + 1) =
      (1 - PowerSeries.X ^ (s * a)) * ZaE s (a + step) step M := by
    unfold ZaE
    rw [Finset.prod_range_succ', mul_comm]
    simp [Nat.mul_add, Nat.add_assoc, Nat.add_comm]
  apply PowerSeries.ext
  intro n
  rw [← ZaI (M := n + 1 + 1) hs hstep (by omega), hsplit,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h : ij.2 ≤ n := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
  rw [ZaI hs hstep (by omega : ij.2 + 1 ≤ n + 1)]
theorem ZaK {s a step : ℕ} (hs : 0 < s) (hstep : 0 < step) :
    ZaG s a step = (1 - qInt s a) * ZaG s (a + step) step := by
  let φ := HahnSeries.ofPowerSeries ℤ ℚ
  change φ (ZaF s a step) = _
  rw [ZaJ hs hstep, map_mul, map_sub, map_one]
  have h : φ (PowerSeries.X ^ (s * a)) = qInt s a := by
    dsimp only [φ]
    rw [HahnSeries.ofPowerSeries_X_pow, qInt, Nat.cast_mul]
  rw [h]
  rfl
theorem ZaL {s a step : ℕ} (hs : 0 < s) (ha : 0 < a) : ZaG s a step ≠ 0 := by
  intro hz
  have hz₀ := congrArg (fun f : Zas => f.coeff 0) hz
  change (HahnSeries.ofPowerSeries ℤ ℚ (ZaF s a step)).coeff (↑(0 : ℕ) : ℤ) = _ at hz₀
  rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at hz₀
  have hp : s * a ≠ 0 := mul_ne_zero (Nat.ne_of_gt hs) (Nat.ne_of_gt ha)
  simp [ZaF, ZaD, Finset.range_one, hp, Ne.symm hp] at hz₀
def ZaM (s a step : ℕ) : Zas :=
  ZaG s a step * ZaG s (step - a) step
def ZaN (s : ℕ) (count : ℕ → ℕ) : Zas :=
  ((PowerSeries.mk fun m => if s ∣ m then (count (m / s) : ℚ) else 0) : PowerSeries ℚ)
def ZaO (n m : ℕ) : Finset (Fin n → Fin m) :=
  Finset.univ.filter StrictMono
lemma ZaP {n m : ℕ} {α : Type*} [AddCommMonoid α]
    (F : (Fin n → Fin m) → α) (hzero : ∀ f : Fin n → Fin m, ¬ Function.Injective f → F f = 0) :
    ∑ f : Fin n → Fin m, F f =
      ∑ c ∈ ZaO n m, ∑ τ : Equiv.Perm (Fin n), F (c ∘ τ) := by
  have h1 : ∑ f : Fin n → Fin m, F f =
      ∑ f ∈ Finset.univ.filter Function.Injective, F f := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : Function.Injective f
    · simp [hf]
    · simp [hf, hzero f hf]
  rw [h1, ← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun (p : (Fin n → Fin m) × Equiv.Perm (Fin n)) _ => p.1 ∘ p.2)
  · intro ⟨c, τ⟩ hp
    rw [Finset.mem_product, ZaO, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp.1.2.injective.comp τ.injective⟩
  · intro ⟨c₁, τ₁⟩ h1 ⟨c₂, τ₂⟩ h2 heq
    rw [Finset.mem_product, ZaO, Finset.mem_filter] at h1 h2
    dsimp only at h1 h2 heq
    have hrange : Set.range c₁ = Set.range c₂ := by
      have hr : Set.range (c₁ ∘ τ₁) = Set.range (c₂ ∘ τ₂) := congrArg Set.range heq
      rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
        Set.range_comp, Equiv.range_eq_univ, Set.image_univ] at hr
    have hc_eq : c₁ = c₂ := by
      have haux : ∀ k : ℕ, ∀ i : Fin n, i.val = k → c₁ i = c₂ i := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro i hik
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : c₁ i ∈ Set.range c₂ := by rw [← hrange]; exact ⟨i, rfl⟩
            rcases hmem with ⟨j, hj⟩
            have hji : j < i := by
              by_contra hge
              have hle : i ≤ j := le_of_not_gt hge
              have := h2.1.2.monotone hle
              rw [hj] at this
              exact not_lt_of_ge this hlt
            have heqj := ih j.val (by show j.val < k; have : j.val < i.val := hji; omega) j rfl
            rw [← heqj] at hj
            exact ne_of_lt hji (h1.1.2.injective hj)
          · have hmem : c₂ i ∈ Set.range c₁ := by rw [hrange]; exact ⟨i, rfl⟩
            rcases hmem with ⟨j, hj⟩
            have hji : j < i := by
              by_contra hge
              have hle : i ≤ j := le_of_not_gt hge
              have := h1.1.2.monotone hle
              rw [hj] at this
              exact not_lt_of_ge this hgt
            have heqj := ih j.val (by show j.val < k; have : j.val < i.val := hji; omega) j rfl
            rw [heqj] at hj
            exact ne_of_lt hji (h2.1.2.injective hj)
      ext i
      exact congrArg Fin.val (haux i.val i rfl)
    subst hc_eq
    have hτ_eq : τ₁ = τ₂ := by
      ext i
      exact congrArg Fin.val (h1.1.2.injective (congrFun heq i))
    subst hτ_eq
    rfl
  · intro f hf
    rw [Finset.mem_filter] at hf
    have hcard : (Finset.univ.image f).card = n := by
      rw [Finset.card_image_of_injective _ hf.2, Finset.card_fin]
    let e := (Finset.univ.image f).orderEmbOfFin hcard
    let c : Fin n → Fin m := fun i => e i
    have hc : StrictMono c := e.strictMono
    have hmem_img : ∀ i : Fin n, ∃ j : Fin n, c j = f i := by
      intro i
      have hfi : f i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
      exact hfi
    let τ_fun : Fin n → Fin n := fun i => Classical.choose (hmem_img i)
    have hτ_spec : ∀ i : Fin n, c (τ_fun i) = f i := fun i => Classical.choose_spec (hmem_img i)
    have hτ_inj : Function.Injective τ_fun := by
      intro i j hij
      apply hf.2
      rw [← hτ_spec i, ← hτ_spec j, hij]
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
    refine ⟨(c, τ), ?_, ?_⟩
    · rw [Finset.mem_product, ZaO, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hc⟩, Finset.mem_univ _⟩
    · ext i
      exact congrArg Fin.val (hτ_spec i)
  · intro _ _
    rfl
lemma ZaQ {n m : ℕ} {S : Type*} [CommRing S]
    (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin n) S) :
    (A * B).det = ∑ c ∈ ZaO n m, (A.submatrix id c).det * (B.submatrix c id).det := by
  rw [Matrix.det_apply]
  have h1 :
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, (A * B) (σ i) i =
      ∑ f : Fin n → Fin m, (∏ i : Fin n, B (f i) i) * (A.submatrix id f).det := by
    simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    simp_rw [Finset.prod_mul_distrib]
    have hpull :
        ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ((∏ i : Fin n, A (σ i) (f i)) * (∏ i : Fin n, B (f i) i)) =
        (∏ i : Fin n, B (f i) i) * (A.submatrix id f).det := by
      rw [Matrix.det_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
      ring
    exact hpull
  rw [h1]
  rw [ZaP (fun f => (∏ i : Fin n, B (f i) i) * (A.submatrix id f).det)]
  · apply Finset.sum_congr rfl
    intro c _
    rw [Matrix.det_apply (M := B.submatrix c id), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    have hsub : A.submatrix id (c ∘ τ) = (A.submatrix id c).submatrix id τ := rfl
    rw [hsub, Matrix.det_permute']
    simp only [Function.comp_apply, Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
    ring
  · intro f hnot
    have hex : ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
      by_contra hno
      apply hnot
      intro i j hij
      by_contra hne
      exact hno ⟨i, j, hne, hij⟩
    rcases hex with ⟨i, j, hne, hfij⟩
    have hdet0 : (A.submatrix id f).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro r
      simp [hfij]
    rw [hdet0, mul_zero]
abbrev State (H d : ℕ) := {h : Fin d → Fin (H + 1) // Antitone h}
abbrev ZaR (H N : ℕ) := {f : Fin H → Fin N // StrictMono f}
theorem ZaS {ι : Type*} {m : ℕ} {p : (ι → Fin m) → Prop} {a b : Subtype p}
    (h : ∀ i, (a.val i).val = (b.val i).val) : a = b :=
  Subtype.ext (funext fun i => Fin.ext (h i))
def ZaT {H d : ℕ} (h : State H d) (r : ℕ) : ℕ :=
  if hr : r < d then (h.1 ⟨r, hr⟩).val else 0
theorem ZaU {H d : ℕ} (h : State H d) (r : Fin d) : ZaT h r.val = (h.val r).val := by
  simp only [ZaT, dif_pos r.isLt]
theorem ZaV {H d : ℕ} (h : State H d) {r : ℕ} (hr : d ≤ r) : ZaT h r = 0 :=
  dif_neg (not_lt_of_ge hr)
theorem ZaW {H d : ℕ} (h : State H d) (r : ℕ) : ZaT h r ≤ H := by
  by_cases hr : r < d
  · exact (dif_pos hr : ZaT h r = _).trans_le (Nat.le_of_lt_succ (h.val ⟨r, hr⟩).isLt)
  · rw [ZaV h (le_of_not_gt hr)]
    exact Nat.zero_le _
theorem ZaX {H d : ℕ} (h : State H d) : Antitone (ZaT h) := by
  intro a b hab
  by_cases hb : b < d
  · have ha : a < d := hab.trans_lt hb
    simp only [ZaT, dif_pos ha, dif_pos hb]
    exact h.prop (show (⟨a, ha⟩ : Fin d) ≤ ⟨b, hb⟩ from hab)
  · rw [ZaV h (le_of_not_gt hb)]
    exact Nat.zero_le _
def ZaY {H d : ℕ} (h : State H d) (i : Fin H) : ℕ :=
  (Finset.univ.filter fun j : Fin d => i.val < (h.1 j).val).card
theorem ZaZ {H d : ℕ} (h : State H d) (i : Fin H) : ZaY h i ≤ d := by
  simpa [ZaY] using (Finset.card_filter_le Finset.univ (fun j : Fin d => i.val < (h.1 j).val))
theorem Zba {H d : ℕ} (h : State H d) : Antitone (ZaY h) := by
  intro i j hij
  apply Finset.card_le_card
  intro r hr
  have hm := (Finset.mem_filter.mp hr).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hij hm⟩
theorem Zbb {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    (down : ∀ i j, i ≤ j → P j → P i) (r : Fin d) :
    r.val < (Finset.univ.filter P).card ↔ P r := by
  by_cases hr : P r
  · have hsub : Finset.Iic r ⊆ Finset.univ.filter P := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, down j r (Finset.mem_Iic.mp hj) hr⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact iff_of_true (by omega) hr
  · have hsub : Finset.univ.filter P ⊆ Finset.Iio r := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun h => hr (down r j h (Finset.mem_filter.mp hj).2))
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    exact iff_of_false (by omega) hr
theorem Zbc {a b d : ℕ} (ha : a ≤ d) (hb : b ≤ d)
    (h : ∀ r : Fin d, r.val < a ↔ r.val < b) : a = b := by
  by_contra hab
  rcases lt_or_gt_of_ne hab with hab | hab
  · exact (Nat.lt_irrefl a) ((h ⟨a, by omega⟩).mpr hab)
  · exact (Nat.lt_irrefl b) ((h ⟨b, by omega⟩).mp hab)
theorem Zbd {H d : ℕ} (h : State H d) (i : Fin H) (j : Fin d) :
    j.val < ZaY h i ↔ i.val < (h.1 j).val :=
  Zbb (fun r => i.val < (h.1 r).val)
    (fun _ _ hij hlt => lt_of_lt_of_le hlt (h.2 hij)) j
def Zbe {H d : ℕ} (h : State H d) : ZaR H (H + d) :=
  ⟨fun i => ⟨ZaY h i.rev + i.val, by have := ZaZ h i.rev; omega⟩,
    fun i j hij => by
      have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij.le
      have hconj := Zba h hrev
      change ZaY h i.rev + i.val < ZaY h j.rev + j.val
      exact Nat.add_lt_add_of_le_of_lt hconj hij⟩
theorem Zbf {H d : ℕ} (f : ZaR H (H + d)) :
    Monotone (fun i => (f.1 i).val - i.val) := by
  cases H with
  | zero => intro i; exact Fin.elim0 i
  | succ H =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := f.2 (Fin.castSucc_lt_succ (i := i))
    change (f.1 i.castSucc).val < (f.1 i.succ).val at h
    change (f.1 i.castSucc).val - i.val ≤ (f.1 i.succ).val - (i.val + 1)
    omega
theorem Zbg {H d : ℕ} (f : ZaR H (H + d)) (i : Fin H) :
    i.val ≤ (f.1 i).val := by
  have hs : (Finset.Iio i).image f.1 ⊆ Finset.Iio (f.1 i) := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Iio.mpr (f.2 (Finset.mem_Iio.mp hl))
  have hc := Finset.card_le_card hs
  rwa [Finset.card_image_of_injective _ f.2.injective, Fin.card_Iio, Fin.card_Iio] at hc
theorem Zbh {H d : ℕ} (f : ZaR H (H + d)) (i : Fin H) :
    (f.1 i).val - i.val ≤ d := by
  let last : Fin H := ⟨H - 1, by have := i.isLt; omega⟩
  have hil : i ≤ last := by change i.val ≤ H - 1; have := i.isLt; omega
  have hmono := Zbf f hil
  have hf := (f.1 last).isLt
  change (f.1 i).val - i.val ≤ (f.1 last).val - (H - 1) at hmono
  have hi := i.isLt
  omega
theorem Zbi {H d : ℕ} :
    Function.Bijective (@Zbe H d) := by
  constructor
  · intro h g he
    have hparts (i : Fin H) : ZaY h i = ZaY g i := by
      have hh := congrArg (fun I : ZaR H (H + d) => (I.1 i.rev).val) he
      simp only [Zbe, Fin.rev_rev] at hh
      omega
    apply ZaS
    intro j
    apply Zbc (d := H) (by have := (h.1 j).isLt; omega)
      (by have := (g.1 j).isLt; omega)
    intro i
    rw [← Zbd, ← Zbd, hparts]
  · intro f
    let a (i : Fin H) := (f.1 i.rev).val - i.rev.val
    have ha : Antitone a := fun _ _ h => Zbf f (Fin.rev_le_rev.mpr h)
    let g (j : Fin d) := (Finset.univ.filter fun i : Fin H => j.val < a i).card
    have hmax (j : Fin d) : g j ≤ H := by simpa [g] using
      (Finset.card_filter_le Finset.univ (fun i : Fin H => j.val < a i))
    let h : State H d := ⟨fun j => ⟨g j, by have := hmax j; omega⟩, fun j l hjl => by
      change g l ≤ g j
      apply Finset.card_le_card
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hjl hh⟩⟩
    have hparts (i : Fin H) : ZaY h i = a i := by
      apply Zbc (ZaZ h i) (Zbh f i.rev)
      intro j
      rw [Zbd]
      exact Zbb (fun l => j.val < a l) (fun _ _ hij hlt => lt_of_lt_of_le hlt (ha hij)) i
    refine ⟨h, Subtype.ext (funext fun i => Fin.ext ?_)⟩
    change ZaY h i.rev + i.val = (f.1 i).val
    rw [hparts]
    simp only [a, Fin.rev_rev, Nat.sub_add_cancel (Zbg f i)]
def Zbj {H d : ℕ} (I : ZaR H (H + d)) : Finset (Fin (H + d)) :=
  Finset.univ \ Finset.univ.image I.1
def Zbk {H d : ℕ} (I : ZaR H (H + d)) : Fin d ↪o Fin (H + d) :=
  (Zbj I).orderEmbOfFin (by
    rw [Zbj, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ I.2.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega)
def Zbl {H d : ℕ} (h g : State H d) : Prop :=
  ∀ r : Fin d, ZaT h (r.val + 1) ≤ ZaT g r.val
def Zbm {H d : ℕ} (h g : State H d) (r : Fin d) : ℕ :=
  ZaT g r.val - max (ZaT h (r.val + 1)) (ZaT g (r.val + 1))
def Zbn {H d : ℕ} (h g : State H d) : ℕ :=
  H - max (ZaT h 0) (ZaT g 0)
def Zbo {H d : ℕ} (s : ℕ) (y : Zas) : Matrix (State H d) (State H d) Zas :=
  fun h g => if Zbl h g then
    y ^ (∑ r, Zbm h g r) * qInt s (∑ r : Fin d, (r.val + 1) * Zbm h g r) *
      (∑ z ∈ Finset.range (Zbn h g + 1), y ^ z)
  else 0
def Zbp {H d : ℕ} (h : State H d) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  (Finset.Icc r d).sup fun i => ZaT h i + ∑ j ∈ Finset.Icc r i, f j
theorem Zbq {H d : ℕ} (h : State H d) (f : ℕ → ℕ) :
    Zbp h f (d + 1) = 0 := by
  simp [Zbp, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self d)]
theorem Zbr {H d : ℕ} (h : State H d) (f : ℕ → ℕ) {r : ℕ} (hr : r ≤ d) :
    Zbp h f r = f r + max (ZaT h r) (Zbp h f (r + 1)) := by
  have hsplit (i : ℕ) (hi : r ≤ i) :
      (∑ j ∈ Finset.Icc r i, f j) = f r + ∑ j ∈ Finset.Icc (r + 1) i, f j := by
    have he : Finset.Icc r i = insert r (Finset.Icc (r + 1) i) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp)]
  have hs : ZaT h r + f r ≤ Zbp h f r := by
    have ht := Finset.le_sup (f := fun i => ZaT h i + ∑ j ∈ Finset.Icc r i, f j)
      (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)
    simpa only [Zbp, Finset.Icc_self, Finset.sum_singleton] using ht
  have ht : Zbp h f (r + 1) ≤ Zbp h f r - f r := by
    apply Finset.sup_le
    intro i hi
    have hik := Finset.mem_Icc.mp hi
    have hb := Finset.le_sup (f := fun i => ZaT h i + ∑ j ∈ Finset.Icc r i, f j)
      (Finset.mem_Icc.mpr ⟨(Nat.le_succ r).trans hik.1, hik.2⟩)
    change _ ≤ Zbp h f r at hb
    rw [hsplit i ((Nat.le_succ r).trans hik.1)] at hb
    omega
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have hik := Finset.mem_Icc.mp hi
    rw [hsplit i hik.1]
    by_cases heq : i = r
    · subst i
      rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self r), Finset.sum_empty, add_zero, add_comm]
      exact Nat.add_le_add_left (le_max_left _ _) _
    · have hmem : i ∈ Finset.Icc (r + 1) d := Finset.mem_Icc.mpr ⟨by omega, hik.2⟩
      have hb : ZaT h i + (∑ j ∈ Finset.Icc (r + 1) i, f j) ≤ Zbp h f (r + 1) :=
        Finset.le_sup (f := fun i => ZaT h i + ∑ j ∈ Finset.Icc (r + 1) i, f j) hmem
      have hm := le_max_right (ZaT h r) (Zbp h f (r + 1))
      omega
  · rw [← max_add_add_left]
    exact max_le (by omega) (by omega)
theorem Zbs {H d : ℕ} (h g : State H d)
    (f : ℕ → ℕ) (_hf : ∀ r, d < r → f r = 0) :
    (Zbl h g ∧ (∀ r : Fin d, f (r.val + 1) = Zbm h g r) ∧
      f 0 ≤ Zbn h g) ↔
    (∀ r ≤ d, ZaT h r + (∑ i ∈ Finset.range (r + 1), f i) ≤ H) ∧
      ∀ r : Fin d, ZaT g r.val =
        (Finset.Icc (r.val + 1) d).sup fun i =>
          ZaT h i + ∑ j ∈ Finset.Icc (r.val + 1) i, f j := by
  have hbase : ZaT g d = Zbp h f (d + 1) := by
    rw [ZaV g le_rfl, Zbq]
  have hmax (r : ℕ) : max (ZaT h r) (ZaT g r) ≤ H :=
    max_le (ZaW h r) (ZaW g r)
  have hz : Zbp h f 0 = f 0 + max (ZaT h 0) (Zbp h f 1) :=
    Zbr h f (Nat.zero_le d)
  constructor
  · rintro ⟨hv, hfreq, hcap⟩
    have hg (r : ℕ) (hr : r ≤ d) : ZaT g r = Zbp h f (r + 1) := by
      induction hr using Nat.decreasingInduction with
      | self => exact hbase
      | of_succ r hr ih =>
        let i : Fin d := ⟨r, hr⟩
        have hk : ZaT h (r + 1) ≤ ZaT g r := hv i
        have hs : f (r + 1) = ZaT g r - max (ZaT h (r + 1)) (ZaT g (r + 1)) :=
          hfreq i
        have hm : max (ZaT h (r + 1)) (ZaT g (r + 1)) ≤ ZaT g r :=
          max_le hk (ZaX g (Nat.le_succ r))
        rw [Zbr h f hr, ← ih, hs, Nat.sub_add_cancel hm]
    have hb : Zbp h f 0 ≤ H := by
      rw [hz, ← hg 0 (Nat.zero_le d)]
      have hh := hmax 0
      change f 0 ≤ H - max (ZaT h 0) (ZaT g 0) at hcap
      omega
    refine ⟨fun r hr => ?_, fun r => hg r.val (Nat.le_of_lt r.isLt)⟩
    have hsup : ZaT h r + (∑ i ∈ Finset.Icc 0 r, f i) ≤ Zbp h f 0 :=
      Finset.le_sup (f := fun i => ZaT h i + ∑ j ∈ Finset.Icc 0 i, f j)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le r, hr⟩)
    simpa only [Nat.range_succ_eq_Icc_zero] using hsup.trans hb
  · rintro ⟨hcap, hfreq⟩
    have hg (r : ℕ) (hr : r ≤ d) : ZaT g r = Zbp h f (r + 1) := by
      rcases hr.eq_or_lt with rfl | hr
      · exact hbase
      · exact hfreq ⟨r, hr⟩
    have hh (r : Fin d) : ZaT g r.val = f (r.val + 1) +
        max (ZaT h (r.val + 1)) (ZaT g (r.val + 1)) := by
      rw [hg r.val (Nat.le_of_lt r.isLt), Zbr h f (Nat.succ_le_of_lt r.isLt),
        ← hg (r.val + 1) (Nat.succ_le_of_lt r.isLt)]
    refine ⟨fun r => ?_, fun r => ?_, ?_⟩
    · rw [hh r]
      exact (le_max_left _ _).trans (Nat.le_add_left _ _)
    · rw [Zbm, hh r, Nat.add_sub_cancel_right]
    · have hb : Zbp h f 0 ≤ H := by
        apply Finset.sup_le
        intro r hr
        simpa only [Nat.range_succ_eq_Icc_zero] using hcap r (Finset.mem_Icc.mp hr).2
      rw [hz, ← hg 0 (Nat.zero_le d)] at hb
      exact Nat.le_sub_of_add_le hb
def Zbt {H d : ℕ} (h : State H d) : State H d :=
  ⟨fun i => ⟨ZaT h (i.val + 1), Nat.lt_succ_of_le (ZaW h _)⟩,
    fun _ _ hle => ZaX h (Nat.succ_le_succ hle)⟩
theorem Zbu {H d : ℕ} (h : State H d) (i : ℕ) :
    ZaT (Zbt h) i = ZaT h (i + 1) := by
  by_cases hi : i < d
  · exact ZaU _ ⟨i, hi⟩
  · rw [ZaV _ (by omega), ZaV _ (by omega)]
theorem Zbv {H d : ℕ} {h g : State H d}
    (hf : (∑ r, Zbm h g r) = 0) (r : Fin d) : Zbm h g r = 0 := by
  have hle : Zbm h g r ≤ ∑ t, Zbm h g t :=
    Finset.single_le_sum (fun (t : Fin d) _ => Nat.zero_le (Zbm h g t)) (Finset.mem_univ r)
  exact Nat.eq_zero_of_le_zero (hf ▸ hle)
theorem Zbw {H d : ℕ} (h g : State H d) :
    (Zbl h g ∧ (∑ r, Zbm h g r) = 0) ↔ g = Zbt h := by
  constructor
  · intro ⟨hv, hf⟩
    have hi := ((Zbs h g (fun _ => 0) (by simp)).mp
      ⟨hv, fun r => (Zbv hf r).symm, Nat.zero_le _⟩).2
    apply ZaS
    intro r
    rw [← ZaU g r, ← ZaU (Zbt h) r, Zbu, hi]
    simp only [Finset.sum_const_zero, add_zero]
    refine le_antisymm (Finset.sup_le fun j hj => ZaX h (Finset.mem_Icc.mp hj).1) ?_
    exact Finset.le_sup (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_of_lt r.isLt⟩)
  · rintro rfl
    refine ⟨fun r => ?_, Finset.sum_eq_zero fun r _ => ?_⟩
    · rw [Zbu]
    · rw [Zbm, Zbu, Zbu,
        max_eq_left (ZaX h (Nat.le_succ _)), Nat.sub_self]
def Zbx (s a : ℕ) : ℤ := (s : ℤ) * (2 * (a : ℤ) + 2)
theorem Zby (s : ℕ) : Monotone (Zbx s) := by
  intro a b hab
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
theorem Zbz {H d s : ℕ} (a : ℤ) (h g : State H d) :
    Zbo s (qInt s (2 * a + 2)) h g = if Zbl h g then
      ∑ z ∈ Finset.range (Zbn h g + 1),
        qInt s ((2 * a + 2) * ((∑ r, Zbm h g r) + z : ℕ) +
          (∑ r : Fin d, (r.val + 1) * Zbm h g r : ℕ))
      else 0 := by
  rw [Zbo]
  split_ifs
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Zax, Zax, ← Zau, ← Zau]
    congr 1
    push_cast <;> ring
  · rfl
theorem ZbA {H d s : ℕ} (a : ℕ) (h g : State H d) :
    Zbo s (qInt s (2 * (a : ℤ) + 2)) h g = if Zbl h g then
      ∑ z ∈ Finset.range (Zbn h g + 1),
        qInt s ((2 * (a : ℤ) + 2) * ((∑ r, Zbm h g r) + z : ℕ) +
          (∑ r : Fin d, (r.val + 1) * Zbm h g r : ℕ))
      else 0 :=
  Zbz a h g
theorem ZbB {H d s : ℕ} (a : ℕ) (h g : State H d) :
    0 ≤ (Zbo s (qInt s (2 * (a : ℤ) + 2)) h g).orderTop := by
  rw [ZbA]
  split_ifs
  · apply ZaC
    intro z _
    rw [Zav, ← WithTop.coe_zero, WithTop.coe_le_coe]
    positivity
  · simp
theorem ZbC {s a u v : ℕ} (hu : 0 < u) :
    ((Zbx s a : ℤ) : WithTop ℤ) ≤
      (qInt s ((2 * (a : ℤ) + 2) * u + v)).orderTop := by
  rw [Zbx, Zav, WithTop.coe_le_coe]
  have h : (1 : ℤ) ≤ u := by exact_mod_cast hu
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : (0 : ℤ) ≤ 2 * (a : ℤ) + 2 := by positivity
  have hw : (0 : ℤ) ≤ v := Int.natCast_nonneg _
  calc
    _ = (2 * (a : ℤ) + 2) * 1 := (mul_one _).symm
    _ ≤ (2 * (a : ℤ) + 2) * u := mul_le_mul_of_nonneg_left h hb
    _ ≤ _ := le_add_of_nonneg_right hw
theorem ZbD {H d s : ℕ} (a : ℕ) (h g : State H d) :
    ((Zbx s a : ℤ) : WithTop ℤ) ≤
      (Zbo s (qInt s (2 * (a : ℤ) + 2)) h g - if g = Zbt h then 1 else 0).orderTop := by
  rw [ZbA]
  by_cases hv : Zbl h g
  · rw [if_pos hv]
    by_cases hf : (∑ r, Zbm h g r) = 0
    · have hz : (∑ r : Fin d, (r.val + 1) * Zbm h g r) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [Zbv hf r, mul_zero]
      rw [if_pos ((Zbw h g).mp ⟨hv, hf⟩), Finset.sum_range_succ']
      have h0 : (qInt s ((2 * (a : ℤ) + 2) * ((∑ r, Zbm h g r) + 0 : ℕ) +
          (∑ r : Fin d, (r.val + 1) * Zbm h g r : ℕ))) = 1 := by simp [hf, hz, Zat]
      rw [h0, add_sub_cancel_right]
      apply ZaC
      intro z _
      exact ZbC (by omega : 0 < (∑ r, Zbm h g r) + (z + 1))
    · have hg : g ≠ Zbt h := fun heq => hf ((Zbw h g).mpr heq).2
      rw [if_neg hg, sub_zero]
      apply ZaC
      intro z _
      exact ZbC (by omega : 0 < (∑ r, Zbm h g r) + z)
  · have hg : g ≠ Zbt h := fun heq => hv ((Zbw h g).mpr heq).1
    simp [hv, hg]
theorem ZbE {H d s : ℕ} (a : ℕ) (h : State H d) :
    ((Zbx s a : ℤ) : WithTop ℤ) ≤
      ((∑ g, Zbo s (qInt s (2 * (a : ℤ) + 2)) h g) - 1).orderTop := by
  have hsum : (∑ g : State H d, if g = Zbt h then (1 : Zas) else 0) = 1 := by simp
  rw [← hsum, ← Finset.sum_sub_distrib]
  exact ZaC _ _ _ (fun g _ => ZbD a h g)
theorem ZbF {ι : Type} [Fintype ι] (T v w : ι → Zas) (B : WithTop ℤ)
    (hT : ∀ i, 0 ≤ (T i).orderTop) (hv : ∀ i, B ≤ (v i - w i).orderTop) :
    B ≤ ((∑ i, T i * v i) - ∑ i, T i * w i).orderTop := by
  rw [← Finset.sum_sub_distrib]
  apply ZaC
  intro i _
  rw [← mul_sub, HahnSeries.orderTop_mul]
  simpa only [zero_add] using add_le_add (hT i) (hv i)
def ZbG {H d : ℕ} (s : ℕ) (a : ℕ) : ℕ → State H d → Zas
  | 0 => fun _ => 1
  | l + 1 => fun h =>
      ∑ g, Zbo s (qInt s (2 * (a : ℤ) + 2)) h g * ZbG s (a + 1) l g
theorem ZbH {H d : ℕ} (s a l : ℕ) (h : State H d) :
    ((Zbx s a : ℤ) : WithTop ℤ) ≤ (ZbG s a l h - 1).orderTop := by
  induction l generalizing a h with
  | zero => simp [ZbG]
  | succ l ih =>
    let T (g : State H d) := Zbo s (qInt s (2 * (a : ℤ) + 2)) h g
    let B : WithTop ℤ := (Zbx s a : ℤ)
    let v := ZbG (H := H) (d := d) s (a + 1) l
    have h₁ : B ≤ ((∑ g, T g * v g) - ∑ g, T g * 1).orderTop :=
      ZbF T v (fun _ => 1) B (ZbB a h)
        (fun g => le_trans (WithTop.coe_le_coe.mpr (Zby s a.le_succ)) (ih (a + 1) g))
    have h₂ : B ≤ ((∑ g, T g) - 1).orderTop := ZbE a h
    change B ≤ ((∑ g, T g * v g) - 1).orderTop
    rw [show ((∑ g, T g * v g) - 1) =
        ((∑ g, T g * v g) - ∑ g, T g * 1) + ((∑ g, T g) - 1) by simp only [mul_one]; ring]
    exact (le_min h₁ h₂).trans HahnSeries.min_orderTop_le_orderTop_add
theorem ZbI {H d : ℕ} (s a l m : ℕ) (h : State H d) :
    ((Zbx s (a + l) : ℤ) : WithTop ℤ) ≤
      (ZbG s a (l + m) h - ZbG s a l h).orderTop := by
  induction l generalizing a h with
  | zero => simpa only [Nat.zero_add, Nat.add_zero, ZbG] using ZbH s a m h
  | succ l ih =>
    rw [show l + 1 + m = (l + m) + 1 by omega, ZbG, ZbG, show a + (l + 1) = a + 1 + l by omega]
    exact ZbF _ _ _ _ (ZbB a h) (ih (a + 1))
theorem ZbJ {H d : ℕ} (s a l : ℕ) (h : State H d) {j : ℤ} (hj : j < 0) :
    (ZbG s a l h).coeff j = 0 := by
  have hbound : 0 ≤ Zbx s a := by unfold Zbx; positivity
  have hv := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hj hbound)).trans_le (ZbH s a l h))
  have h₁ : (1 : Zas).coeff j = 0 := by
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [HahnSeries.orderTop_one, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    exact hj
  simpa only [HahnSeries.coeff_sub, h₁, sub_zero] using hv
def tail {H d : ℕ} (s a : ℕ) (h : State H d) : Zas :=
  ((PowerSeries.mk fun N => (ZbG s a (N + 1) h).coeff N) : PowerSeries ℚ)
theorem ZbK {H d : ℕ} (s a : ℕ) (h : State H d) (N : ℕ) :
    (tail s a h).coeff N = (ZbG s a (N + 1) h).coeff N := by
  change (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk _)).coeff (↑N : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
theorem ZbL {H d : ℕ} (s a : ℕ) (h : State H d) {j : ℤ} (hj : j < 0) :
    (tail s a h).coeff j = 0 := by
  change (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk _)).coeff j = 0
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨N, hN⟩
  change (N : ℤ) = j at hN
  omega
theorem ZbM {s : ℕ} (hs : 0 < s) (a N : ℕ) :
    (N : ℤ) < Zbx s (a + (N + 1)) := by
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  unfold Zbx
  refine (show (N : ℤ) < 2 * ((a + (N + 1) : ℕ) : ℤ) + 2 by omega).trans_le ?_
  exact le_mul_of_one_le_left (by positivity) hs'
theorem ZbN {H d s : ℕ} (hs : 0 < s) (a l : ℕ) (h : State H d) :
    ((Zbx s (a + l) : ℤ) : WithTop ℤ) ≤ (tail s a h - ZbG s a l h).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro j hj
  rw [HahnSeries.coeff_sub, sub_eq_zero]
  by_cases hj' : 0 ≤ j
  · lift j to ℕ using hj'
    rw [ZbK]
    by_cases hl : l ≤ j + 1
    · let m := j + 1 - l
      have hlen : l + m = j + 1 := Nat.add_sub_cancel' hl
      have hv := HahnSeries.coeff_eq_zero_of_lt_orderTop (hj.trans_le (ZbI s a l m h))
      rwa [hlen, HahnSeries.coeff_sub, sub_eq_zero] at hv
    · let m := l - (j + 1)
      have hlen : j + 1 + m = l := Nat.add_sub_cancel' (by omega)
      have hb := WithTop.coe_lt_coe.mpr (ZbM hs a j)
      have hv := HahnSeries.coeff_eq_zero_of_lt_orderTop
        (hb.trans_le (ZbI s a (j + 1) m h))
      rw [hlen, HahnSeries.coeff_sub, sub_eq_zero] at hv
      exact hv.symm
  · rw [ZbL s a h (lt_of_not_ge hj'), ZbJ s a l h (lt_of_not_ge hj')]
def ZbO {H d : ℕ} (v : ℕ → State H d → Zas) : Prop :=
  ∀ N : ℤ, ∃ A : ℕ, ∀ a ≥ A, ∀ h, ∀ j ≤ N, (v a h - 1).coeff j = 0
theorem ZbP {H d s : ℕ} (v : ℕ → State H d → Zas)
    (hv : ∀ a h, v a h = ∑ g, Zbo s (qInt s (2 * (a : ℤ) + 2)) h g * v (a + 1) g)
    (a l : ℕ) (B : WithTop ℤ) (hend : ∀ g, B ≤ (v (a + l) g - 1).orderTop) (h : State H d) :
    B ≤ (v a h - ZbG s a l h).orderTop := by
  induction l generalizing a h with
  | zero => simpa only [Nat.add_zero, ZbG] using hend h
  | succ l ih =>
    rw [hv a h, ZbG]
    refine ZbF _ _ _ _ (ZbB a h) (fun g => ih (a + 1) ?_ g)
    simpa only [show a + 1 + l = a + (l + 1) by omega] using hend
theorem ZbQ {H d s : ℕ} (hs : 0 < s) (v : ℕ → State H d → Zas)
    (hv : ∀ a h, v a h = ∑ g, Zbo s (qInt s (2 * (a : ℤ) + 2)) h g * v (a + 1) g)
    (hzero : ZbO v) : ∀ a h, v a h = tail s a h := by
  intro a h
  ext j
  obtain ⟨A, hA⟩ := hzero j
  let l := A + j.toNat + 1
  have hend (g : State H d) : (((j + 1 : ℤ)) : WithTop ℤ) ≤ (v (a + l) g - 1).orderTop := by
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro k hk
    have hk' := WithTop.coe_lt_coe.mp hk
    exact hA _ (by dsimp [l]; omega) g k (by omega)
  have h₁ := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (Int.lt_add_one_iff.mpr (le_refl j))).trans_le
      (ZbP v hv a l _ hend h))
  have hj : j < Zbx s (a + l) :=
    (show j ≤ (j.toNat : ℤ) by omega).trans_lt ((ZbM hs a j.toNat).trans_le
      (Zby s (by dsimp [l]; omega : a + (j.toNat + 1) ≤ a + l)))
  have h₂ := HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr hj).trans_le (ZbN hs a l h))
  rw [HahnSeries.coeff_sub, sub_eq_zero] at h₁ h₂
  exact h₁.trans h₂.symm
def newton (s a : ℕ) : Polynomial Zas :=
  ∏ j ∈ Finset.range a, (1 - Polynomial.C (qInt s j) * Polynomial.X)
def ZbR (s : ℕ) : ℕ → Polynomial Zas
  | 0 => 1
  | a + 1 => newton s (a + 1) - newton s a
def phi {H d : ℕ} (s : ℕ) (g : State H d) : Matrix (Fin H) (Fin (H + d)) Zas :=
  fun i j => ((Polynomial.X ^ i.val) * ZbR s (ZaY g i.rev)).coeff j.val
def ZbS {H d : ℕ} (s : ℕ) : Matrix (State H d) (State H d) Zas :=
  fun h g => qInt s (-(H : ℤ) * d.choose 2) * (Matrix.submatrix (phi s g) id (Zbe h).1).det
def ZbT (s : ℕ) (y : Zas) (r : ℕ) : Polynomial Zas :=
  let X := (Polynomial.X : Polynomial Zas)
  Polynomial.C (qInt s r) *
    (X ^ (r + 1) + (if r = 0 then 0 else Polynomial.C y * X ^ (r - 1)) -
      Polynomial.C (1 + y) * X ^ r)
def ZbU (H d s : ℕ) : Polynomial Zas := Polynomial.X ^ H * newton s d
def ZbV (H d s : ℕ) (y : Zas) (r : ℕ) : Polynomial Zas :=
  let p := ZbT s y r
  let Zlc := ZbU H d s
  p - Polynomial.C (p.coeff (H + d) / Zlc.coeff (H + d)) * Zlc
theorem ZbW {s : ℕ} (y : Zas) {r i : ℕ} (hi : r + 1 < i) :
    (ZbT s y r).coeff i = 0 := by
  have h₁ : i ≠ r + 1 := by omega
  have h₂ : i ≠ r - 1 := by omega
  have h₃ : i ≠ r := by omega
  rw [ZbT, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add]
  split_ifs <;> simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg h₁,
    if_neg h₂, if_neg h₃, Polynomial.coeff_zero, mul_zero, add_zero, sub_zero]
theorem ZbX (s : ℕ) (y : Zas) (r : ℕ) :
    (ZbT s y r).coeff (r + 1) = qInt s r := by
  have h₂ : r + 1 ≠ r - 1 := by omega
  have h₃ : r + 1 ≠ r := by omega
  rw [ZbT, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add]
  split_ifs <;> simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
    Polynomial.coeff_X_pow, if_neg h₂, if_neg h₃, Polynomial.coeff_zero, mul_zero,
    add_zero, sub_zero, mul_one]
def ZbY (H d s : ℕ) (y : Zas) : Matrix (Fin (H + d)) (Fin (H + d)) Zas :=
  fun i r => (ZbV H d s y r.val).coeff i.val
def ZbZ {H d : ℕ} (K : Matrix (Fin (H + d)) (Fin (H + d)) Zas) :
    Matrix (State H d) (State H d) Zas :=
  fun h g => (K.submatrix (Zbe h).1 (Zbe g).1).det
def gauge {H d : ℕ} (s : ℕ) (y : Zas) : Matrix (State H d) (State H d) Zas :=
  (((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ))) • ZbZ (ZbY H d s y)
def Zca {ι : Type} (f : ι → Zas)
    (hb : Set.IsPWO (⋃ i, (f i).support))
    (hf : ∀ e, {i | (f i).coeff e ≠ 0}.Finite) : Zas :=
  (HahnSeries.SummableFamily.mk f hb hf).hsum
def Zcb (s : ℕ) (a : ℤ) (l : ℕ) : Zas :=
  ∏ j ∈ Finset.range l, (1 - qInt s (a + j))
theorem Zcc (s : ℕ) (a : ℤ) (l : ℕ) :
    Zcb s a (l + 1) = Zcb s a l * (1 - qInt s (a + l)) :=
  Finset.prod_range_succ _ _
theorem Zcd (s : ℕ) (a : ℤ) (l : ℕ) :
    Zcb s a (l + 1) = (1 - qInt s a) * Zcb s (a + 1) l := by
  unfold Zcb
  rw [Finset.prod_range_succ']
  simp [Nat.cast_add, add_comm, add_left_comm, mul_comm]
theorem Zce (s : ℕ) (a : ℤ) (u v : ℕ) :
    Zcb s a (u + v) = Zcb s a u * Zcb s (a + u) v := by
  simp [Zcb, Finset.prod_range_add, Nat.cast_add, add_assoc]
theorem Zcf (s : ℕ) (a : ℤ) (l : ℕ) :
    Zcb s (a + 1) l * (1 - qInt s a) =
      Zcb s a l * (1 - qInt s (a + l)) := by
  rw [mul_comm, ← Zcd, Zcc]
theorem Zcg {s : ℕ} (hs : 0 < s) {a : ℤ} (ha : 0 < a) (l : ℕ) :
    (Zcb s a l).orderTop = 0 := by
  induction l with
  | zero => simp [Zcb]
  | succ l ih => rw [Zcc, HahnSeries.orderTop_mul, ih,
      Zay hs (by omega), zero_add]
theorem Zch {s : ℕ} (hs : 0 < s) {a : ℤ} (ha : 0 < a) (l : ℕ) :
    Zcb s a l ≠ 0 := by
  intro hz
  have h := Zcg hs ha l
  rw [hz, HahnSeries.orderTop_zero] at h
  exact WithTop.top_ne_coe h
theorem Zci (s : ℕ) (e : ℤ) :
    1 - qInt s e = -qInt s e * (1 - qInt s (-e)) := by
  have h : qInt s e * qInt s (-e) = 1 := by rw [← Zau, add_neg_cancel, Zat]
  rw [neg_mul, mul_sub, mul_one, h]
  ring
theorem Zcj (s : ℕ) (a : ℤ) (l : ℕ) :
    Zcb s a l = (-1 : Zas) ^ l * qInt s ((l : ℤ) * a + l.choose 2) *
      Zcb s (1 - a - l) l := by
  induction l with
  | zero => simp [Zcb, Zat]
  | succ l ih =>
    have hrev : Zcb s (1 - a - (l + 1 : ℕ)) (l + 1) =
        (1 - qInt s (-(a + l))) * Zcb s (1 - a - l) l := by
      rw [Zcd]
      push_cast
      ring_nf
    rw [Zcc, ih, Zci s (a + l), hrev]
    rw [Nat.choose_succ_succ' l 1, Nat.choose_one_right, pow_succ]
    push_cast
    rw [show (((l : ℤ) + 1) * a + ((l : ℤ) + l.choose 2)) =
      (l * a + l.choose 2) + (a + l) by ring]
    rw [Zau s ((l : ℤ) * a + l.choose 2) (a + l)]
    ring
theorem Zck (s d : ℕ) : (newton s d).natDegree ≤ d := by
  unfold newton
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hf (j : ℕ) : (1 - Polynomial.C (qInt s j) * Polynomial.X).natDegree ≤ 1 := by
    refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le (by simp) ?_)
    simpa using (Polynomial.natDegree_C_mul_le (qInt s j) (Polynomial.X : Polynomial Zas))
  simpa using (Finset.sum_le_sum fun j (_ : j ∈ Finset.range d) => hf j)
theorem Zcl (s d : ℕ) : newton s (d + 1) =
    newton s d * (1 - Polynomial.C (qInt s d) * Polynomial.X) :=
  Finset.prod_range_succ _ _
theorem Zcm (s d : ℕ) :
    (newton s d).coeff d = (-1 : Zas) ^ d * qInt s (d.choose 2) := by
  induction d with
  | zero => simp [newton, Zat]
  | succ d ih =>
    have hz : (newton s d).coeff (d + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Zck s d) (Nat.lt_succ_self d))
    rw [Zcl, mul_sub, mul_one, Polynomial.coeff_sub, ← mul_assoc,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hz, ih, pow_succ, Nat.choose_succ_succ d 1,
      Nat.choose_one_right, Nat.cast_add, Zau]
    ring
theorem Zcn (s a : ℕ) : (ZbR s a).natDegree ≤ a := by
  cases a with
  | zero => simp [ZbR]
  | succ a =>
    simpa [ZbR] using Polynomial.natDegree_sub_le_of_le (Zck s (a + 1))
      ((Zck s a).trans a.le_succ)
theorem Zco (s a : ℕ) :
    (ZbR s a).coeff a = (-1 : Zas) ^ a * qInt s (a.choose 2) := by
  cases a with
  | zero => simp [ZbR, Zat]
  | succ a =>
    rw [ZbR, Polynomial.coeff_sub, Zcm,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((Zck s a).trans_lt a.lt_succ_self), sub_zero]
section GaugeProof
open Polynomial
abbrev LP := Polynomial Zas
def rowF (s i a : ℕ) : LP := X ^ i * ZbR s a
def remOp (H d s : ℕ) : LP →ₗ[Zas] LP where
  toFun p := p - C (p.coeff (H + d) / (ZbU H d s).coeff (H + d)) *
    ZbU H d s
  map_add' p q := by
    simp only [coeff_add, add_div, map_add, add_mul]
    ring
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul, coeff_C_mul, mul_div_assoc, map_mul]
    ring
def rawOp (s : ℕ) (y : Zas) : LP →ₗ[Zas] LP where
  toFun p := let z := p.comp (C (qInt s 1) * X)
    (X - C (1 + y)) * z + C y * z.divX
  map_add' p q := by simp only [add_comp, divX_add, mul_add]; ring
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul, C_mul_comp, divX_C_mul]
    ring
theorem Zcp (s r : ℕ) : qInt s 1 ^ r = qInt s r := by
  rw [Zax, one_mul]
theorem Zcq (s a : ℕ) : ZbR s (a + 1) =
    -(C (qInt s a) * X * newton s a) := by
  rw [ZbR, Zcl]
  ring
theorem Zcr (s a : ℕ) : ∑ b ∈ Finset.range (a + 1), ZbR s b = newton s a := by
  induction a with
  | zero => simp [ZbR, newton]
  | succ a ih => rw [Finset.sum_range_succ, ih, ZbR]; ring
theorem Zcs (s : ℕ) (y : Zas) (r : ℕ) :
    rawOp s y (X ^ r) = ZbT s y r := by
  simp only [rawOp, LinearMap.coe_mk, AddHom.coe_mk, X_pow_comp, mul_pow, ← map_pow,
    Zcp, divX_C_mul, divX_X_pow, mul_ite, mul_zero, ZbT]
  split_ifs <;> ring
theorem Zct (s a : ℕ) :
    (1 - X) * (newton s a).comp (C (qInt s 1) * X) = newton s (a + 1) := by
  induction a with
  | zero => simp [newton, Zat]
  | succ a ih =>
    rw [Zcl s a, mul_comp, ← mul_assoc, ih, Zcl s (a + 1)]
    simp only [sub_comp, one_comp, C_mul_comp, X_comp, ← mul_assoc, ← map_mul, ← Zau]
    rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl]
theorem Zcu (s r a : ℕ) (y : Zas) :
    rawOp s y (rowF s r (a + 1)) = C (-qInt s r) *
      (rowF s r (a + 2) + C (y * qInt s (a + 1)) * X ^ r * newton s (a + 1)) := by
  let z := -(C (qInt s r * qInt s (a + 1)) * X ^ r *
    (newton s a).comp (C (qInt s 1) * X))
  have hc : (rowF s r (a + 1)).comp (C (qInt s 1) * X) = X * z := by
    simp only [rowF, Zcq, mul_comp, neg_comp, C_comp, X_comp, X_pow_comp,
      mul_pow, ← map_pow, Zcp, z, map_mul]
    rw [Zau]
    simp only [map_mul]
    ring
  have hdiv : (X * z).divX = z := by
    ext j
    rw [coeff_divX, coeff_X_mul]
  have hz : (1 - X) * z = -(C (qInt s r * qInt s (a + 1)) * X ^ r * newton s (a + 1)) := by
    rw [show (1 - X) * z = -(C (qInt s r * qInt s (a + 1)) * X ^ r *
      ((1 - X) * (newton s a).comp (C (qInt s 1) * X))) by dsimp [z]; ring, Zct]
  change (X - C (1 + y)) * _ + C y * _ = _
  rw [hc, hdiv, show (X - C (1 + y)) * (X * z) + C y * z =
    (1 - X) * z * (C y - X) by simp only [map_add, map_one]; ring, hz]
  simp only [rowF, Zcq, map_mul, map_neg, Nat.cast_succ]
  ring
theorem Zcv {H d s : ℕ} (y : Zas) (g : State H d)
    (i : Fin H) (j : Fin (H + d)) :
    (phi s g * (ZbY H d s y).transpose) i j =
      (remOp H d s (rawOp s y (rowF s i.val (ZaY g i.rev)))).coeff j.val := by
  let p := rowF s i.val (ZaY g i.rev)
  have hp : p.natDegree < H + d := by
    apply lt_of_le_of_lt (natDegree_mul_le_of_le (natDegree_X_pow _).le (Zcn _ _))
    have := ZaZ g i.rev
    have := i.isLt
    omega
  have hx (r : ℕ) : remOp H d s (rawOp s y (X ^ r)) = ZbV H d s y r := by
    rw [Zcs]
    rfl
  change (∑ r : Fin (H + d), p.coeff r.val *
    (ZbV H d s y r.val).coeff j.val) = (remOp H d s (rawOp s y p)).coeff j.val
  rw [Fin.sum_univ_eq_sum_range (fun r => p.coeff r * (ZbV H d s y r).coeff j.val)]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hp]
  simp only [← smul_eq_C_mul, map_sum, map_smul, finsetSum_coeff, coeff_smul, hx, smul_eq_mul]
def rowAct (s : ℕ) (y : Zas) (i a : ℕ) : LP :=
  if a = 0 then C (1 + y) * X ^ i - X ^ (i + 1) -
    (if i = 0 then 0 else C y * X ^ (i - 1))
  else rowF s i (a + 1) + C (y * qInt s a) * X ^ i * newton s a
theorem Zcw (s : ℕ) (y : Zas) (i a : ℕ) :
    rawOp s y (rowF s i a) = C (-qInt s i) * rowAct s y i a := by
  cases a with
  | zero =>
    simp only [rowF, ZbR, mul_one, Zcs, rowAct, if_true, map_neg]
    dsimp only [ZbT]
    ring
  | succ a => simpa only [rowAct, Nat.succ_ne_zero, if_false, Nat.cast_succ] using Zcu s i a y
def Zcx {H N : ℕ} (I : Fin H → Fin N) (F : Fin H → LP) : Zas :=
  (Matrix.of fun i j => (F i).coeff (I j).val).det
theorem Zcy {H d : ℕ} (K : Matrix (Fin (H + d)) (Fin (H + d)) Zas)
    (A : Matrix (Fin H) (Fin (H + d)) Zas) (h : State H d) :
    ((A * K.transpose).submatrix id (Zbe h).val).det =
      ∑ g, ZbZ K h g * (A.submatrix id (Zbe g).val).det := by
  let I := (Zbe h).val
  rw [show (A * K.transpose).submatrix id I = A * K.transpose.submatrix id I by rfl,
    ZaQ]
  let e := Equiv.ofBijective (@Zbe H d) Zbi
  refine Finset.sum_bij (fun f hf => e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
  · simp
  · intro a ha b hb heq
    exact congrArg Subtype.val (e.symm.injective heq)
  · intro g _
    exact ⟨(Zbe g).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Zbe g).prop⟩,
      e.symm_apply_apply g⟩
  · intro f hf
    have he : (Zbe (e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩)).val = f :=
      congrArg Subtype.val (e.apply_symm_apply ⟨f, (Finset.mem_filter.mp hf).2⟩)
    rw [show (K.transpose.submatrix id I).submatrix f id =
      (K.submatrix I f).transpose by rfl, Matrix.det_transpose, ZbZ, he, mul_comm]
theorem Zcz {H d s : ℕ} (y : Zas) (h g : State H d) :
    (gauge s y * ZbS s : Matrix (State H d) (State H d) Zas) h g = qInt s (-(H : ℤ) * d.choose 2) *
      Zcx (Zbe h).val
        (fun i : Fin H => remOp H d s (rowAct s y i.val (ZaY g i.rev))) := by
  let K := ZbY H d s y
  let I := (Zbe h).val
  let F (i : Fin H) := remOp H d s (rowAct s y i.val (ZaY g i.rev))
  have he : ((phi s g * K.transpose).submatrix id I) =
      Matrix.of (fun i j => -qInt s i.val * (F i).coeff (I j).val) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, K, Zcv, Zcw,
      ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, F]
  have hdet : ((phi s g * K.transpose).submatrix id I).det =
      ((∏ i : Fin H, -qInt s i.val) * Zcx I F) := by
    rw [he, Zcx, ← Matrix.det_mul_column]
    rfl
  have hp : (∏ i : Fin H, -qInt s i.val) = (-1 : Zas) ^ H * qInt s (H.choose 2) := by
    have hq (u : ℕ) : (∏ i ∈ Finset.range u, qInt s (i : ℤ)) = qInt s (u.choose 2) := by
      induction u with
      | zero => simp [Zat]
      | succ u hu =>
        rw [Finset.prod_range_succ, hu, ← Zau, Nat.choose_succ_succ, Nat.choose_one_right]
        push_cast
        congr 1
        omega
    rw [show (fun i : Fin H => -qInt s i.val) = (fun i => (-1 : Zas) * qInt s i.val) by
      funext i; simp]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (fun j => qInt s (j : ℤ)), hq]
  have hc : ((-1 : Zas) ^ H * qInt s (-(H.choose 2 : ℤ))) *
      ((-1 : Zas) ^ H * qInt s (H.choose 2)) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
      ← Zau, neg_add_cancel, Zat]
  calc
    _ = qInt s (-(H : ℤ) * d.choose 2) *
        (((-1 : Zas) ^ H * qInt s (-(H.choose 2 : ℤ))) *
          ((phi s g * K.transpose).submatrix id I).det) := by
      rw [Zcy]
      simp only [Matrix.mul_apply, gauge, Matrix.smul_apply, smul_eq_mul, ZbS,
        Finset.mul_sum, K]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by rw [hdet, hp, ← mul_assoc _ _ (Zcx I F), hc, one_mul]
def retain {α : Type} [Fintype α] (p : α → Prop) : Finset α :=
  @Finset.filter α p (Classical.decPred p) Finset.univ
theorem ZcA {α : Type} [Fintype α] (p : α → Prop) (a : α) :
    a ∈ retain p ↔ p a := by simp [retain]
def rowAlt {H N : ℕ} (I : Fin H → Fin N) (L : LP →ₗ[Zas] LP) :
    LP [⋀^Fin H]→ₗ[Zas] Zas :=
  Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun j => (Polynomial.lcoeff Zas (I j).val).comp L)
theorem ZcB {H N : ℕ} (I : Fin H → Fin N) (L : LP →ₗ[Zas] LP)
    (F : Fin H → LP) : rowAlt I L F = Zcx I (fun i => L (F i)) := rfl
theorem ZcC {H : ℕ} {α : Type} [Fintype α]
    (A : LP [⋀^Fin H]→ₗ[Zas] Zas) (D : Fin H → Finset α) (F : Fin H → α → LP) :
    A (fun i => ∑ a ∈ D i, F i a) =
      ∑ b ∈ retain (fun b : Fin H → α => ∀ i, b i ∈ D i), A (fun i => F i (b i)) := by
  change A.toMultilinearMap _ = _
  rw [MultilinearMap.map_sum_finset]
  rw [show Fintype.piFinset D = retain (fun b : Fin H → α => ∀ i, b i ∈ D i) by
    ext b; simp [ZcA]]
  rfl
theorem ZcD {H : ℕ} {α : Type} [Fintype α] [LinearOrder α]
    (A : LP [⋀^Fin H]→ₗ[Zas] Zas) (D : Fin H → Finset α) (F : Fin H → α → LP)
    (hcancel : ∀ i j : Fin H, i.val + 1 = j.val → ∀ c ∈ D i,
      F i c ≠ 0 → ∃ t : Zas, (∑ b ∈ (D j).filter (· < c), F j b) = t • F i c) :
    (∑ b ∈ retain (fun b : Fin H → α => ∀ i, b i ∈ D i), A (fun i => F i (b i))) =
      ∑ b ∈ retain (fun b : Fin H → α => (∀ i, b i ∈ D i) ∧ Monotone b),
        A (fun i => F i (b i)) := by
  let S (k : ℕ) := Finset.univ.filter fun b : Fin H → α => (∀ i, b i ∈ D i) ∧
    ∀ i j : Fin H, i.val + 1 = j.val → j.val < k → b i ≤ b j
  let V (b : Fin H → α) := A (fun i => F i (b i))
  have hS (k : ℕ) (b : Fin H → α) :
      b ∈ S k ↔ (∀ i, b i ∈ D i) ∧ ∀ i j : Fin H, i.val + 1 = j.val → j.val < k → b i ≤ b j := by
    simp [S]
  have hb0 : S 0 = retain (fun b : Fin H → α => ∀ i, b i ∈ D i) := by ext b; simp [S, ZcA]
  have hbH : S H = retain (fun b : Fin H → α => (∀ i, b i ∈ D i) ∧ Monotone b) := by
    ext b
    rw [hS, ZcA]
    simp only [and_congr_right_iff]
    intro _
    constructor
    · intro hb
      cases H with
      | zero => intro i; exact Fin.elim0 i
      | succ H => exact Fin.monotone_iff_le_succ.mpr fun i => hb i.castSucc i.succ rfl i.succ.isLt
    · intro hb i j hij _
      exact hb (show i ≤ j from by change i.val ≤ j.val; omega)
  rw [← hb0, ← hbH]
  change ∑ b ∈ S 0, V b = ∑ b ∈ S H, V b
  have step : ∀ k ≤ H, (∑ b ∈ S 0, V b) = ∑ b ∈ S k, V b := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hk0 : k = 0
      · subst k
        congr 1
        ext b
        rw [hS, hS]
        exact ⟨fun hb => ⟨hb.1, fun i j hij hj => by omega⟩,
          fun hb => ⟨hb.1, fun i j hij hj => by omega⟩⟩
      let i : Fin H := ⟨k - 1, by omega⟩
      let j : Fin H := ⟨k, by omega⟩
      have hij : i.val + 1 = j.val := by change k - 1 + 1 = k; omega
      have hne : i ≠ j := fun h => by rw [h] at hij; omega
      have he : S (k + 1) = (S k).filter fun b => b i ≤ b j := by
        ext b
        rw [hS (k + 1) b, Finset.mem_filter, hS k b]
        refine ⟨fun hb => ⟨⟨hb.1, fun p q hp hq => hb.2 p q hp (by omega)⟩,
          hb.2 i j hij (Nat.lt_succ_self k)⟩, ?_⟩
        intro hb
        refine ⟨hb.1.1, fun p q hp hq => ?_⟩
        by_cases hl : q.val < k
        · exact hb.1.2 p q hp hl
        · have hq' : q = j := Fin.ext (by change q.val = k; omega)
          have hp' : p = i := Fin.ext (by change p.val = k - 1; omega)
          simpa only [hp', hq'] using hb.2
      let T := (S k).filter fun b => b j < b i
      have hsum : ∑ b ∈ T, V b = 0 := by
        let tag (b : Fin H → α) := Function.update b j (b i)
        rw [← Finset.sum_fiberwise_of_maps_to (t := T.image tag)
          (fun b hb => Finset.mem_image_of_mem tag hb)]
        apply Finset.sum_eq_zero
        intro t ht
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
        have hdom := (hS k b).mp (Finset.mem_filter.mp hb).1
        have hmem (c : α) (hc : c ∈ D j) (hlt : c < b i) : Function.update b j c ∈ T := by
          refine Finset.mem_filter.mpr ⟨(hS _ _).mpr ⟨fun p => ?_, fun p q hp hq => ?_⟩, ?_⟩
          · by_cases hp : p = j
            · subst p; simpa using hc
            · simpa [Function.update_of_ne hp] using hdom.1 p
          · have hpj : p ≠ j := fun he => by subst p; change k + 1 = q.val at hp; omega
            have hqj : q ≠ j := fun he => by subst q; exact (Nat.lt_irrefl k) hq
            simpa [Function.update_of_ne hpj, Function.update_of_ne hqj] using hdom.2 p q hp hq
          · simpa [Function.update_of_ne hne] using hlt
        have htag (c : α) : tag (Function.update b j c) = tag b := by
          funext p
          by_cases hp : p = j <;> simp [tag, hp, Function.update_of_ne hne]
        have hfib : (T.filter fun a => tag a = tag b) =
            ((D j).filter (· < b i)).image (Function.update b j) := by
          ext a
          rw [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨ha, he⟩
            have heq : Function.update b j (a j) = a := by
              funext p
              by_cases hp : p = j
              · subst p; simp
              · simpa [tag, Function.update_of_ne hp] using (congrFun he p).symm
            have hi' : a i = b i := by
              simpa [tag, Function.update_of_ne hne] using congrFun he i
            have had := (hS k a).mp (Finset.mem_filter.mp ha).1
            exact ⟨a j, Finset.mem_filter.mpr ⟨had.1 j, hi' ▸ (Finset.mem_filter.mp ha).2⟩, heq⟩
          · rintro ⟨c, hc, rfl⟩
            exact ⟨hmem c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2, htag c⟩
        rw [hfib, Finset.sum_image]
        · let R (p : Fin H) := F p (b p)
          have huv (c : α) : V (Function.update b j c) = A (Function.update R j (F j c)) := by
            unfold V
            apply congrArg (fun rows => A rows)
            funext p
            by_cases hp : p = j
            · subst p; simp
            · simp [R, Function.update_of_ne hp]
          simp_rw [huv]
          rw [← A.map_update_sum]
          by_cases hR : F i (b i) = 0
          · let G := Function.update R j (∑ a ∈ (D j).filter (· < b i), F j a)
            have hG : G i = 0 := by simp [G, R, Function.update_of_ne hne, hR]
            change A G = 0
            rw [← Function.update_eq_self i G, hG]
            exact A.toMultilinearMap.map_update_zero G i
          · obtain ⟨u, hu⟩ := hcancel i j hij (b i) (hdom.1 i) hR
            rw [hu, A.map_update_smul]
            suffices A (Function.update R j (F i (b i))) = 0 by simp [this]
            apply A.map_eq_zero_of_eq _ (i := i) (j := j) _ hne
            simp [R, Function.update_of_ne hne]
        · intro p _ q _ hh
          simpa using congrFun hh j
      rw [he]
      have hs := Finset.sum_filter_add_sum_filter_not (s := S k) (fun b => b i ≤ b j) V
      rw [show (S k).filter (fun b => ¬ b i ≤ b j) = T by simp [T, not_le]] at hs
      rw [hsum, add_zero] at hs
      exact hs.symm
  exact step H le_rfl
def geom (y : Zas) (v : ℕ) : Zas := ∑ r ∈ Finset.range (v + 1), y ^ r
theorem ZcE (y : Zas) (v : ℕ) (hv : 0 < v) :
    geom y (v + 1) = (1 + y) * geom y v - y * geom y (v - 1) := by
  have hrec (w : ℕ) : geom y (w + 1) = geom y w + y ^ (w + 1) :=
    Finset.sum_range_succ _ _
  have hv' := hrec (v - 1)
  rw [Nat.sub_add_cancel hv] at hv'
  rw [hrec, pow_succ]
  linear_combination -y * hv'
def ZcF {H : ℕ} (i : Fin H) : Fin (H + 1) :=
  ⟨i.val - 1, by have := i.isLt; omega⟩
def mix {H : ℕ} (z : ℕ) (y : Zas) : Matrix (Fin H) (Fin (H + 1)) Zas :=
  fun i j => if i.val < z then
    (if j = i.castSucc then 1 + y else 0) - (if j = i.succ then 1 else 0) -
      (if 0 < i.val then if j = ZcF i then y else 0 else 0)
  else if j = i.succ then 1 else 0
def mixCof {H : ℕ} (z : ℕ) (y : Zas) (v : Fin (H + 1)) : Zas :=
  (-1) ^ v.val * ((mix z y).submatrix id v.succAbove).det
theorem ZcG {H : ℕ} (z : ℕ) (y : Zas) (i : Fin H) :
    ∑ j : Fin (H + 1), mix z y i j * mixCof z y j = 0 := by
  let M : Matrix (Fin (H + 1)) (Fin (H + 1)) Zas := Matrix.of fun p =>
    Fin.cases (mix z y i) (mix z y) p
  have hM : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
    (show M 0 = M i.succ from rfl)
  rw [Matrix.det_succ_row_zero] at hM
  change (∑ j : Fin (H + 1), (-1 : Zas) ^ j.val * mix z y i j *
    ((mix z y).submatrix id j.succAbove).det) = 0 at hM
  simpa only [mixCof, mul_left_comm, mul_assoc] using hM
theorem ZcH {H : ℕ} (z : ℕ) (y : Zas) (hz : z ≤ H) :
    mixCof z y (0 : Fin (H + 1)) = (-1) ^ z := by
  rw [mixCof, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Matrix.det_of_isLowerTriangular]
  · have hdiag (i : Fin H) :
        ((mix z y).submatrix id Fin.succ) i i = if i.val < z then -1 else 1 := by
      have hn : i.succ ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this
      have hp : i.succ ≠ ZcF i := by
        intro h
        have he := congrArg Fin.val h
        change i.val + 1 = i.val - 1 at he
        omega
      simp [Matrix.submatrix_apply, mix, hn, hp]
    simp_rw [hdiag]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    apply Eq.trans (b := (Finset.range z).card) _ (Finset.card_range z)
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact Fin.ext h
    · intro a ha
      have hh := Finset.mem_range.mp ha
      exact ⟨⟨a, hh.trans_le hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
  · intro i j hij
    have hij' : i.val < j.val := hij
    have h1 : j.succ ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
    have h2 : j.succ ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this; omega
    have h3 : j.succ ≠ ZcF i := by
      intro he
      have := congrArg Fin.val he
      change j.val + 1 = i.val - 1 at this
      omega
    simp [mix, Matrix.submatrix_apply, h1, h2, h3]
theorem ZcI {H : ℕ} (z : ℕ) (y : Zas) (i : Fin H) :
    mixCof z y i.succ = if i.val < z then
      (1 + y) * mixCof z y i.castSucc -
        (if 0 < i.val then y * mixCof z y (ZcF i) else 0)
      else 0 := by
  have h := ZcG z y i
  by_cases hi : i.val < z
  · rw [if_pos hi]
    by_cases hpos : 0 < i.val <;>
      simp [mix, hi, hpos, sub_mul, Finset.sum_sub_distrib, ite_mul] at h ⊢ <;>
      linear_combination -h
  · simpa [mix, hi, ite_mul] using h
theorem ZcJ {H : ℕ} (z : ℕ) (y : Zas) (hz : z ≤ H) (v : Fin (H + 1)) :
    mixCof z y v = if v.val ≤ z then (-1) ^ z * geom y v.val else 0 := by
  have hh (k : ℕ) (hk : k < H + 1) :
      mixCof z y (⟨k, hk⟩ : Fin (H + 1)) =
        if k ≤ z then (-1) ^ z * geom y k else 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa [geom] using ZcH z y hz
      | succ k =>
        let i : Fin H := ⟨k, by omega⟩
        change mixCof z y i.succ = _
        rw [ZcI]
        by_cases hkz : k < z
        · rw [if_pos (show i.val < z from hkz), if_pos (Nat.succ_le_of_lt hkz)]
          have hs : mixCof z y i.castSucc = (-1 : Zas) ^ z * geom y k := by
            rw [show i.castSucc = ⟨k, by omega⟩ by apply Fin.ext; rfl]
            simpa only [if_pos hkz.le] using ih k (Nat.lt_succ_self k) (by omega)
          rw [hs]
          by_cases hk0 : 0 < k
          · have hp : mixCof z y (ZcF i) = (-1 : Zas) ^ z * geom y (k - 1) := by
              rw [show ZcF i = ⟨k - 1, by omega⟩ by apply Fin.ext; rfl]
              simpa only [if_pos (show k - 1 ≤ z by omega)] using ih (k - 1) (by omega) (by omega)
            rw [if_pos (show 0 < i.val from hk0), hp, ZcE y k hk0]
            ring
          · have : k = 0 := by omega
            subst k
            simp [i, geom, Finset.sum_range_succ] <;> ring
        · simp [i, hkz, show ¬ k + 1 ≤ z by omega]
  exact hh v.val v.isLt
def parts {H d : ℕ} (h : State H d) (i : Fin H) : ℕ := ZaY h i.rev
theorem ZcK {H d : ℕ} (h : State H d) : Monotone (parts h) :=
  fun _ _ hle => Zba h (Fin.rev_le_rev.mpr hle)
theorem ZcL {H d : ℕ} (h : State H d) (i : Fin H) : parts h i ≤ d :=
  ZaZ h i.rev
theorem ZcM {H d : ℕ} (h : State H d) (i : Fin H) (r : ℕ) :
    r < parts h i ↔ i.rev.val < ZaT h r := by
  by_cases hr : r < d
  · simpa only [parts, ZaU h (⟨r, hr⟩ : Fin d)] using Zbd h i.rev ⟨r, hr⟩
  · rw [ZaV h (by omega)]
    exact iff_of_false (not_lt_of_ge ((ZcL h i).trans (by omega))) (Nat.not_lt_zero _)
theorem ZcN {H d : ℕ} (h : State H d) (i : Fin H) :
    parts h i = 0 ↔ i.val < H - ZaT h 0 := by
  have h := ZcM h i 0
  rw [Fin.val_rev] at h
  have hi := i.isLt
  omega
theorem ZcO {H d : ℕ} (h g : State H d) :
    Zbl h g ↔ ∀ i : Fin H, parts h i ≤ parts g i + 1 := by
  constructor
  · intro hs i
    by_contra! hi
    have hr : parts g i < d := by have := ZcL h i; omega
    let r : Fin d := ⟨parts g i, hr⟩
    have h₁ := (ZcM h i (r.val + 1)).mp hi
    have h₂ := (ZcM g i r.val).mpr (lt_of_lt_of_le h₁ (hs r))
    exact (Nat.lt_irrefl _) h₂
  · intro hs r
    by_contra! hr
    let j : Fin H := ⟨ZaT g r.val, hr.trans_le (ZaW h _)⟩
    have h₁ : r.val + 1 < parts h j.rev := (ZcM _ _ _).mpr (by simpa [j] using hr)
    have h₂ : parts g j.rev ≤ r.val := by
      by_contra! he
      have hh := (ZcM g j.rev r.val).mp he
      simpa [j] using hh
    have := hs j.rev
    omega
theorem ZcP {H : ℕ} (a : ℕ) (ha : a ≤ H) :
    (Finset.univ.filter fun i : Fin H => i.rev.val < a).card = a := by
  apply Eq.trans (b := (Finset.range a).card) _ (Finset.card_range a)
  apply Finset.card_bij (fun i _ => i.rev.val)
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ he
    exact Fin.rev_injective (Fin.ext he)
  · intro u hu
    have h := Finset.mem_range.mp hu
    let i : Fin H := ⟨u, h.trans_le ha⟩
    exact ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i] using h⟩, by simp [i]⟩
theorem ZcQ {H d : ℕ} {h g : State H d} (hv : Zbl h g) (r : Fin d) :
    (Finset.univ.filter fun i : Fin H => parts g i = r.val + 1 ∧ parts h i ≤ parts g i).card =
      Zbm h g r := by
  let L := ZaT g r.val
  let U := max (ZaT h (r.val + 1)) (ZaT g (r.val + 1))
  let P := Finset.univ.filter fun i : Fin H => i.rev.val < L
  let Q := Finset.univ.filter fun i : Fin H => i.rev.val < U
  have hUL : U ≤ L := max_le (hv r) (ZaX g (by omega))
  have hQP : Q ⊆ P := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans_le hUL⟩
  have he : (Finset.univ.filter fun i : Fin H => parts g i = r.val + 1 ∧ parts h i ≤ parts g i) = P \ Q := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, P, Q, L, U, lt_max_iff,
      ← ZcM h, ← ZcM g]
    omega
  rw [he, Finset.card_sdiff_of_subset hQP, ZcP L (ZaW g _),
    ZcP U (max_le (ZaW h _) (ZaW g _))]
  rfl
theorem ZcR {H d : ℕ} : Function.Injective (@parts H d) := by
  intro h g he
  apply Zbi.injective
  apply ZaS
  intro i
  change parts h i + i.val = parts g i + i.val
  rw [he]
theorem ZcS {H d : ℕ} (b : Fin H → ℕ) (hb : Monotone b) (hd : ∀ i, b i ≤ d) :
    ∃ h : State H d, parts h = b := by
  let I : ZaR H (H + d) := ⟨fun i => ⟨b i + i.val, by have := hd i; have := i.isLt; omega⟩,
    fun i j hij => Nat.add_lt_add_of_le_of_lt (hb hij.le) hij⟩
  obtain ⟨h, hh⟩ := Zbi.surjective I
  refine ⟨h, funext fun i => ?_⟩
  have hci := congrArg (fun J : ZaR H (H + d) => (J.val i).val) hh
  change parts h i + i.val = b i + i.val at hci
  omega
theorem ZcT {H : ℕ} (F : (Fin H → Fin (H + 1)) → Zas) :
    (∑ c ∈ ZaO H (H + 1), F c) = ∑ v : Fin (H + 1), F v.succAbove := by
  have hI : Function.Injective (Fin.succAbove (n := H)) := by
    intro p q hpq
    by_contra hne
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
    exact (Fin.succAbove_ne p i) ((congrFun hpq i).trans hi)
  have he : ZaO H (H + 1) = Finset.univ.image Fin.succAbove := by
    ext f
    simp only [ZaO, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      let I : ZaR H (H + 1) := ⟨f, hf⟩
      let P (i : Fin H) : Prop := (f i).val - i.val = 0
      let v : Fin (H + 1) := ⟨(Finset.univ.filter P).card, by
        have hc := Finset.card_filter_le Finset.univ P
        rw [Finset.card_univ, Fintype.card_fin] at hc
        omega⟩
      refine ⟨v, funext fun i => ?_⟩
      have hv : i.val < v.val ↔ P i := Zbb P (fun a b hab hb => by
        have he := Zbf I hab
        change (f a).val - a.val ≤ (f b).val - b.val at he
        unfold P at hb ⊢
        omega) i
      have hl := Zbg I i
      have hu := Zbh I i
      change i.val ≤ (f i).val at hl
      change (f i).val - i.val ≤ 1 at hu
      by_cases hi : i.val < v.val
      · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
        have h := hv.mp hi
        apply Fin.ext
        change (f i).val - i.val = 0 at h
        change i.val = (f i).val
        omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt hi)]
        have h := mt hv.mpr hi
        apply Fin.ext
        change (f i).val - i.val ≠ 0 at h
        change i.val + 1 = (f i).val
        omega
    · rintro ⟨v, rfl⟩
      exact Fin.strictMono_succAbove v
  rw [he, Finset.sum_image (hI.injOn)]
theorem ZcU {H : ℕ} (a b : ℕ) (hb : b ≤ H) :
    (Finset.univ.filter fun i : Fin H => a ≤ i.val ∧ i.val < b).card = b - a := by
  apply Eq.trans (b := (Finset.Ico a b).card) _ (Nat.card_Ico a b)
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ h; exact Fin.ext h
  · intro i hi
    obtain ⟨ha, hh⟩ := Finset.mem_Ico.mp hi
    exact ⟨⟨i, hh.trans_le hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hh⟩, rfl⟩
theorem ZcV {H N : ℕ} (I : Fin H → Fin N) (L : LP →ₗ[Zas] LP)
    (s z : ℕ) (hz : z ≤ H) (y : Zas) (R : Fin H → LP)
    (hR : ∀ i : Fin H, i.val < z → R i = rowAct s y i.val 0) :
    rowAlt I L R =
      ∑ v ∈ Finset.univ.filter (fun v : Fin (H + 1) => v.val ≤ z), geom y v.val *
        rowAlt I L (fun i => if i.val < z then rowF s i.val (if i.val < v.val then 0 else 1) else R i) := by
  let P (j : Fin (H + 1)) : LP :=
    if h : j.val ≤ z then X ^ j.val else R (j.pred (fun hj => by subst j; simp at h))
  let A := mix (H := H) z y
  let B : Matrix (Fin (H + 1)) (Fin H) Zas :=
    Matrix.of fun i j => (L (P i)).coeff (I j).val
  have hterm (j : Fin (H + 1)) (a : Zas) :
      (∑ l : Fin (H + 1), (if l = j then a else 0) • P l) = a • P j := by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hm (i : Fin H) : (∑ j : Fin (H + 1), A i j • P j) = R i := by
    by_cases hi : i.val < z
    · rw [hR i hi]
      have hcc : i.castSucc.val ≤ z := hi.le
      have hss : i.succ.val ≤ z := Nat.succ_le_of_lt hi
      have hpp : (ZcF i).val ≤ z := by change i.val - 1 ≤ z; omega
      by_cases hp : i.val = 0
      · have hh : ¬ 0 < i.val := by omega
        simp only [A, mix, if_pos hi, if_neg hh, sub_smul, zero_smul, Finset.sum_sub_distrib,
          Finset.sum_const_zero, sub_zero, hterm]
        simp [P, hi, hcc, hss, rowAct, hp, smul_eq_C_mul, show z ≠ 0 by omega]
      · have hh : 0 < i.val := by omega
        simp only [A, mix, if_pos hi, if_pos hh, sub_smul, Finset.sum_sub_distrib, hterm]
        simp [P, hi.le, hi, rowAct, hp, ZcF, smul_eq_C_mul, show i.val ≤ z + 1 by omega]
    · have hss : ¬ i.succ.val ≤ z := by change ¬ i.val + 1 ≤ z; omega
      simp only [A, mix, if_neg hi, hterm, one_smul]
      simp [P, hi, hss]
  have hM : (Matrix.of fun i j => (L (R i)).coeff (I j).val) = A * B := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, ← hm i]
    simp only [map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul, B, Matrix.of_apply]
  conv_lhs => rw [ZcB, Zcx, hM, ZaQ, ZcT]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  let b := v.val
  have hcof : (-1 : Zas) ^ b * (A.submatrix id v.succAbove).det =
      if b ≤ z then (-1) ^ z * geom y b else 0 := ZcJ z y hz v
  have hn (a : ℕ) : (-1 : Zas) ^ a * (-1) ^ a = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  have hdet : (A.submatrix id v.succAbove).det =
      (-1 : Zas) ^ b * (if b ≤ z then (-1) ^ z * geom y b else 0) := by
    rw [← hcof, ← mul_assoc, hn, one_mul]
  rw [hdet]
  by_cases hv : b ≤ z
  · rw [if_pos hv, if_pos hv]
    let F (i : Fin H) := if i.val < z then rowF s i.val (if i.val < b then 0 else 1) else R i
    let c (i : Fin H) : Zas := if b ≤ i.val ∧ i.val < z then -1 else 1
    have hP (i : Fin H) : P (v.succAbove i) = c i • F i := by
      by_cases hi : i.val < b
      · have hz' := hi.trans_le hv
        rw [Fin.succAbove_of_castSucc_lt _ _ hi]
        simp [P, F, c, hi, hz', hz'.le, not_le_of_gt hi, rowF, ZbR]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt hi)]
        by_cases hz' : i.val < z
        · have hsz : i.val + 1 ≤ z := hz'
          simp [P, F, c, hi, Nat.le_of_not_gt hi, hz', hsz, rowF, Zcq, Zat, newton, pow_succ] <;> ring
        · have hsz : ¬ i.val + 1 ≤ z := by omega
          simp [P, F, c, hz', hsz]
    have hB : (B.submatrix v.succAbove id).det = rowAlt I L (fun i => c i • F i) := by
      rw [ZcB, Zcx]
      simp_rw [← hP]
      rfl
    have hc : (∏ i : Fin H, c i) = (-1) ^ (z - b) := by
      simp only [c, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, one_pow, mul_one,
        ZcU b z hz]
    rw [hB, (rowAlt I L).map_smul_univ, hc]
    have he : (-1 : Zas) ^ b * (-1) ^ z * (-1) ^ (z - b) = 1 := by
      rw [← pow_add, ← pow_add, show b + z + (z - b) = z + z by omega, pow_add, hn]
    change _ = geom y b * rowAlt I L F
    simp only [smul_eq_mul]
    rw [show (-1 : Zas) ^ b * ((-1) ^ z * geom y b) *
      ((-1) ^ (z - b) * rowAlt I L F) =
      ((-1 : Zas) ^ b * (-1) ^ z * (-1) ^ (z - b)) * (geom y b * rowAlt I L F) by ring,
      he, one_mul]
  · simp [b] at hv
    simp [b, not_le_of_gt hv]
def ZcW {H d : ℕ} (g : State H d) (i : Fin H) : Fin (d + 2) :=
  ⟨parts g i + 1, by have := ZcL g i; omega⟩
def ZcX (d : ℕ) (i v : ℕ) : Fin (d + 2) :=
  ⟨if i < v then 0 else 1, by split_ifs <;> omega⟩
def ZcY {H d : ℕ} (g : State H d) (v : ℕ) (i : Fin H) : Finset (Fin (d + 2)) :=
  if parts g i = 0 then {ZcX d i.val v} else Finset.Iic (ZcW g i)
def ZcZ {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d) (i : Fin H) (b : Fin (d + 2)) :
    Zas := if parts g i = 0 ∨ b = ZcW g i then 1 else y * qInt s (parts g i)
def Zda {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d) (i : Fin H) (b : Fin (d + 2)) :
    LP := ZcZ s y g i b • rowF s i.val b.val
theorem Zdb {H d : ℕ} (g : State H d) (v : ℕ) (i : Fin H) (b : Fin (d + 2))
    (hb : b ∈ ZcY g v i) : b ≤ ZcW g i := by
  by_cases ha : parts g i = 0
  · rw [ZcY, if_pos ha, Finset.mem_singleton] at hb
    subst b
    change (if i.val < v then 0 else 1) ≤ parts g i + 1
    split_ifs <;> omega
  · simpa [ZcY, ha] using hb
theorem Zdc {M : ℕ} (s i : ℕ) (c : Fin M) :
    ∑ b ∈ Finset.Iio c, rowF s i b.val = X ^ i * ∑ k ∈ Finset.range c.val, ZbR s k := by
  simp only [rowF, Finset.mul_sum]
  apply Finset.sum_bij (fun b _ => b.val)
  · intro b hb
    have hh : b < c := Finset.mem_Iio.mp hb
    exact Finset.mem_range.mpr hh
  · intro a _ b _ h; exact Fin.ext h
  · intro a ha
    have h := Finset.mem_range.mp ha
    exact ⟨⟨a, h.trans c.isLt⟩, Finset.mem_Iio.mpr h, rfl⟩
  · intros; rfl
theorem Zdd {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d)
    (i : Fin H) (c : Fin (d + 2)) (ha : parts g i ≠ 0) (hc : c ≤ ZcW g i) :
    (∑ b ∈ Finset.Iio c, Zda s y g i b) =
      (y * qInt s (parts g i)) • (X ^ i.val * ∑ k ∈ Finset.range c.val, ZbR s k) := by
  rw [← Zdc, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hn := ne_of_lt ((Finset.mem_Iio.mp hb).trans_le hc)
  simp [Zda, ZcZ, ha, hn]
theorem Zde {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d) (v : ℕ) (i : Fin H) :
    (∑ b ∈ ZcY g v i, Zda s y g i b) =
      if parts g i = 0 then rowF s i.val (if i.val < v then 0 else 1)
      else rowAct s y i.val (parts g i) := by
  by_cases ha : parts g i = 0
  · simp [ZcY, ha, Zda, ZcZ, ZcX]
  · have he : Finset.Iic (ZcW g i) = insert (ZcW g i) (Finset.Iio (ZcW g i)) := by
      ext b; simp [le_iff_eq_or_lt]
    rw [ZcY, if_neg ha, he, Finset.sum_insert (by simp), Zdd s y g i _ ha le_rfl]
    simp only [Zda, ZcZ, or_true, if_true, one_smul, rowAct, if_neg ha,
      ZcW, Zcr, smul_eq_C_mul, mul_assoc]
theorem Zdf {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d) (v : ℕ)
    (i j : Fin H) (hij : i.val + 1 = j.val) (c : Fin (d + 2))
    (hc : c ∈ ZcY g v i) (hF : Zda s y g i c ≠ 0) :
    ∃ t : Zas, (∑ b ∈ (ZcY g v j).filter (· < c), Zda s y g j b) =
      t • Zda s y g i c := by
  have hle := ZcK g (show i ≤ j from by change i.val ≤ j.val; omega)
  by_cases ha : parts g j = 0
  · have hi : parts g i = 0 := by omega
    have he : c = ZcX d i.val v := by simpa [ZcY, hi] using hc
    have h := show ZcX d i.val v ≤ ZcX d j.val v by
      change (if i.val < v then 0 else 1) ≤ (if j.val < v then 0 else 1)
      split_ifs <;> omega
    refine ⟨0, ?_⟩
    rw [zero_smul, ZcY, if_pos ha]
    apply Finset.sum_eq_zero
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_singleton, he] at hb
    exact (not_lt_of_ge h (hb.1 ▸ hb.2)).elim
  · have hcap : c ≤ ZcW g j := (Zdb g v i c hc).trans
      (show ZcW g i ≤ ZcW g j from by change parts g i + 1 ≤ parts g j + 1; omega)
    have he : (ZcY g v j).filter (· < c) = Finset.Iio c := by
      ext b
      simp only [ZcY, if_neg ha, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Iio]
      exact ⟨And.right, fun hb => ⟨hb.le.trans hcap, hb⟩⟩
    rw [he, Zdd s y g j c ha hcap]
    by_cases hc0 : c.val = 0
    · exact ⟨0, by simp [hc0]⟩
    · let r := c.val - 1
      have hr : c.val = r + 1 := by unfold r; omega
      let u := -ZcZ s y g i c * qInt s r
      have hp : Zda s y g i c = u • (X ^ j.val * newton s r) := by
        simp only [Zda, rowF, hr, Zcq, u, smul_eq_C_mul, map_neg, map_mul, ← hij, pow_succ]
        ring
      have hu : u ≠ 0 := by intro he; exact hF (by simp [hp, he])
      refine ⟨y * qInt s (parts g j) / u, ?_⟩
      rw [hp, smul_smul, div_mul_cancel₀ _ hu, hr, Zcr]
theorem Zdg {H d N : ℕ} (I : Fin H → Fin N) (L : LP →ₗ[Zas] LP)
    (s : ℕ) (y : Zas) (g : State H d) (v : ℕ) :
    rowAlt I L (fun i => if parts g i = 0 then rowF s i.val (if i.val < v then 0 else 1)
        else rowAct s y i.val (parts g i)) =
      ∑ b ∈ retain (fun b : Fin H → Fin (d + 2) =>
        (∀ i, b i ∈ ZcY g v i) ∧ Monotone b),
        (∏ i : Fin H, ZcZ s y g i (b i)) * rowAlt I L (fun i => rowF s i.val (b i).val) := by
  simp_rw [← Zde s y g v]
  refine (ZcC (rowAlt I L) (ZcY g v) (Zda s y g)).trans ?_
  refine (ZcD (rowAlt I L) (ZcY g v) (Zda s y g) (Zdf s y g v)).trans ?_
  apply Finset.sum_congr rfl
  intro b _
  simp only [Zda, AlternatingMap.map_smul_univ, smul_eq_mul]
def shapeB {H d : ℕ} (h : State H d) (i : Fin H) : Fin (d + 2) :=
  ⟨parts h i, by have := ZcL h i; omega⟩
def zeros {H d : ℕ} (h : State H d) : ℕ := H - ZaT h 0
theorem Zdh {H d : ℕ} (h g : State H d) (v : ℕ) (hv : v ≤ zeros g) :
    (∀ i, shapeB h i ∈ ZcY g v i) ↔ Zbl h g ∧ v = min (zeros g) (zeros h) := by
  constructor
  · intro hb
    have hs : Zbl h g := (ZcO h g).mpr fun i =>
      Zdb g v i (shapeB h i) (hb i)
    refine ⟨hs, Zbc (d := H) (hv.trans (Nat.sub_le ..))
      ((min_le_left _ _).trans (Nat.sub_le ..)) fun i => ?_⟩
    rw [lt_min_iff]
    by_cases hi : i.val < zeros g
    · have ha := (ZcN g i).2 hi
      have he : shapeB h i = ZcX d i.val v := by simpa [ZcY, ha] using hb i
      have hh := congrArg Fin.val he
      change parts h i = (if i.val < v then 0 else 1) at hh
      rw [and_iff_right hi]
      change i.val < v ↔ i.val < H - ZaT h 0
      rw [← ZcN h i, hh]
      split_ifs <;> simp_all
    · exact iff_of_false (fun hp => hi (hp.trans_le hv)) (fun hp => hi hp.1)
  · rintro ⟨hs, rfl⟩ i
    have hb := (ZcO h g).mp hs i
    by_cases ha : parts g i = 0
    · rw [ZcY, if_pos ha, Finset.mem_singleton]
      apply Fin.ext
      change parts h i = (if i.val < min (zeros g) (zeros h) then 0 else 1)
      have hgi := (ZcN g i).mp ha
      by_cases hi : i.val < min (zeros g) (zeros h)
      · rw [if_pos hi]
        exact (ZcN h i).mpr ((lt_min_iff.mp hi).2)
      · rw [if_neg hi]
        have hneq : parts h i ≠ 0 := fun h0 => hi (lt_min_iff.mpr ⟨hgi, (ZcN h i).mp h0⟩)
        omega
    · rw [ZcY, if_neg ha, Finset.mem_Iic]
      exact hb
theorem Zdi {α : Type*} (s : ℕ) (T : Finset α) (f : α → ℤ) :
    (∏ a ∈ T, qInt s (f a)) = qInt s (∑ a ∈ T, f a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Zat]
  | @insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Zau]
def Zdj {H d : ℕ} (s : ℕ) (y : Zas) (h g : State H d) : Zas :=
  y ^ (∑ r, Zbm h g r) *
    qInt s (∑ r : Fin d, (r.val + 1) * Zbm h g r)
theorem Zdk {H d : ℕ} (s : ℕ) (y : Zas) (h g : State H d)
    (hv : Zbl h g) :
    (∏ i : Fin H, ZcZ s y g i (shapeB h i)) = Zdj s y h g := by
  let T := Finset.univ.filter (fun i : Fin H => 0 < parts g i ∧ parts h i ≤ parts g i)
  let S := (Finset.univ : Finset (Fin d)).image (fun r => r.val + 1)
  have hW (i : Fin H) : ZcZ s y g i (shapeB h i) =
      if 0 < parts g i ∧ parts h i ≤ parts g i then y * qInt s (parts g i) else 1 := by
    by_cases ha : parts g i = 0
    · simp [ZcZ, ha]
    · by_cases hb : parts h i ≤ parts g i
      · have hn : shapeB h i ≠ ZcW g i := by
          intro he
          have hh := congrArg Fin.val he
          change parts h i = parts g i + 1 at hh
          omega
        simp [ZcZ, ha, hn, hb, Nat.pos_of_ne_zero ha]
      · have he : shapeB h i = ZcW g i := Fin.ext (by
          have := (ZcO h g).mp hv i
          change parts h i = parts g i + 1
          omega)
        simp [ZcZ, he, hb]
  have hmap (i : Fin H) (hi : i ∈ T) : parts g i ∈ S := by
    have hi' := (Finset.mem_filter.mp hi).2.1
    let r : Fin d := ⟨parts g i - 1, by have := ZcL g i; omega⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by change parts g i - 1 + 1 = parts g i; omega⟩
  have hb (r : Fin d) : (T.filter fun i => parts g i = r.val + 1).card = Zbm h g r := by
    rw [← ZcQ hv r]
    congr 1
    ext i
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  simp_rw [hW]
  rw [← Finset.prod_filter, ← Finset.prod_fiberwise_of_maps_to' (s := T) (t := S) hmap
    (fun a => y * qInt s a)]
  simp only [Finset.prod_const]
  rw [show S = Finset.univ.image (fun r : Fin d => r.val + 1) from rfl,
    Finset.prod_image (fun a _ b _ he => Fin.ext (by omega))]
  simp_rw [hb, mul_pow, Zax]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Zdi, Zdj]
  congr 1
theorem Zdl (H d s : ℕ) : remOp H d s (ZbU H d s) = 0 := by
  have hn : (ZbU H d s).coeff (H + d) ≠ 0 := by
    rw [ZbU, Nat.add_comm H d, Polynomial.coeff_X_pow_mul, Zcm]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zaw _ _)
  change ZbU H d s - C (_ / _) * ZbU H d s = 0
  rw [div_self hn, map_one, one_mul, sub_self]
theorem Zdm {H d s : ℕ} (I : Fin H → Fin (H + d))
    (b : Fin H → Fin (d + 2)) (hm : Monotone b)
    (hb : ∃ i : Fin H, d < (b i).val) :
    rowAlt I (remOp H d s) (fun i => rowF s i.val (b i).val) = 0 := by
  obtain ⟨i, hi⟩ := hb
  let j : Fin H := ⟨H - 1, by have := i.isLt; omega⟩
  have hij : i ≤ j := by change i.val ≤ H - 1; have := i.isLt; omega
  have hmono : (b i).val ≤ (b j).val := hm hij
  have hb' := (b j).isLt
  have he : (b j).val = d + 1 := by omega
  have hj : j.val + 1 = H := by change H - 1 + 1 = H; have := i.isLt; omega
  have hrow : rowF s j.val (b j).val = (-qInt s d) • ZbU H d s := by
    simp only [rowF, he, Zcq, ZbU, ← hj, pow_succ, smul_eq_C_mul, map_neg]
    ring
  rw [ZcB, Zcx]
  apply Matrix.det_eq_zero_of_row_eq_zero j
  intro t
  simp [hrow, Zdl]
theorem Zdn {H d s : ℕ} (I : Fin H → Fin (H + d))
    (y : Zas) (g : State H d) (v : ℕ) (hv : v ≤ zeros g) :
    (∑ b ∈ retain (fun b : Fin H → Fin (d + 2) =>
      (∀ i, b i ∈ ZcY g v i) ∧ Monotone b),
      (∏ i : Fin H, ZcZ s y g i (b i)) *
        rowAlt I (remOp H d s) (fun i => rowF s i.val (b i).val)) =
      ∑ h : State H d, if Zbl h g ∧ v = min (zeros g) (zeros h) then
        Zdj s y h g * rowAlt I (remOp H d s) (fun i => rowF s i.val (parts h i)) else 0 := by
  let S := retain fun b : Fin H → Fin (d + 2) =>
    (∀ i, b i ∈ ZcY g v i) ∧ Monotone b
  let T := S.filter fun b => ∀ i, (b i).val ≤ d
  let U := (Finset.univ : Finset (State H d)).filter fun h => Zbl h g ∧ v = min (zeros g) (zeros h)
  let F (b : Fin H → Fin (d + 2)) := (∏ i : Fin H, ZcZ s y g i (b i)) *
    rowAlt I (remOp H d s) (fun i => rowF s i.val (b i).val)
  have hT : T = U.image shapeB := by
    ext b
    simp only [T, S, U, Finset.mem_filter, ZcA, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨⟨hc, hm⟩, hb⟩
      have hmono : Monotone (fun i => (b i).val) := fun i j hij => hm hij
      obtain ⟨h, he⟩ := ZcS (fun i => (b i).val) hmono hb
      have hb' : shapeB h = b := funext fun i => Fin.ext (congrFun he i)
      exact ⟨h, (Zdh h g v hv).mp (hb' ▸ hc), hb'⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨(Zdh h g v hv).mpr hh, ZcK h⟩, ZcL h⟩
  have hI : Function.Injective (shapeB : State H d → Fin H → Fin (d + 2)) := by
    intro h h' hh
    exact ZcR (funext fun i => congrArg Fin.val (congrFun hh i))
  change (∑ b ∈ S, F b) = _
  have hsub : T ⊆ S := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub, hT, Finset.sum_image hI.injOn]
  · unfold U
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hval : Zbl h g ∧ v = min (zeros g) (zeros h)
    · simp only [if_pos hval]
      exact congrArg (fun a : Zas => a * rowAlt I (remOp H d s)
        (fun i => rowF s i.val (parts h i))) (Zdk s y h g hval.1)
    · simp [hval]
  · intro b hb hn
    have hh : ∃ i : Fin H, d < (b i).val := by
      contrapose! hn
      exact Finset.mem_filter.mpr ⟨hb, hn⟩
    simp only [F, Zdm I b ((ZcA _ _).mp hb).2 hh, mul_zero]
def Zdo {H d : ℕ} (g : State H d) : Finset (Fin (H + 1)) :=
  Finset.univ.filter fun v => v.val ≤ zeros g
theorem Zdp {H d s : ℕ} (y : Zas) (h g : State H d) (m : Zas) :
    (∑ v ∈ Zdo g, geom y v.val *
      (if Zbl h g ∧ v.val = min (zeros g) (zeros h) then
        Zdj s y h g * m else 0)) = Zbo s y h g * m := by
  by_cases hv : Zbl h g
  · have hc : min (zeros g) (zeros h) = Zbn h g := by
      unfold zeros Zbn
      omega
    let u : Fin (H + 1) := ⟨min (zeros g) (zeros h), Nat.lt_succ_of_le
      ((min_le_left _ _).trans (Nat.sub_le H (ZaT g 0)))⟩
    have hu : u ∈ Zdo g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_le_left _ _⟩
    have hu' (v : Fin (H + 1)) : v.val = min (zeros g) (zeros h) ↔ v = u :=
      ⟨fun he => Fin.ext (show v.val = u.val from he), fun he => congrArg Fin.val he⟩
    simp only [hv, true_and, hu', mul_ite, mul_zero, Finset.sum_ite_eq', if_pos hu, Zbo, if_true]
    change geom y (min (zeros g) (zeros h)) * (Zdj s y h g * m) = _
    rw [hc]
    unfold geom Zdj
    ring
  · simp [hv, Zbo]
theorem Zdq {H d s : ℕ} (I : Fin H → Fin (H + d))
    (y : Zas) (g : State H d) :
    rowAlt I (remOp H d s) (fun i => rowAct s y i.val (parts g i)) =
      ∑ h : State H d, Zbo s y h g * rowAlt I (remOp H d s) (fun i => rowF s i.val (parts h i)) := by
  let A := rowAlt I (remOp H d s)
  let R (i : Fin H) := rowAct s y i.val (parts g i)
  let V (v : Fin (H + 1)) (i : Fin H) :=
    if i.val < zeros g then rowF s i.val (if i.val < v.val then 0 else 1) else R i
  let M (h : State H d) := A (fun i => rowF s i.val (parts h i))
  let Q (v : Fin (H + 1)) (h : State H d) :=
    if Zbl h g ∧ v.val = min (zeros g) (zeros h) then Zdj s y h g * M h else 0
  change A R = ∑ h : State H d, Zbo s y h g * M h
  have h0 : A R = ∑ v ∈ Zdo g, geom y v.val * A (V v) :=
    ZcV I (remOp H d s) s (zeros g) (Nat.sub_le H (ZaT g 0)) y R
      (fun i hi => by dsimp only [R]; rw [(ZcN g i).mpr hi])
  have h1 (v : Fin (H + 1)) (hv : v ∈ Zdo g) : A (V v) = ∑ h : State H d, Q v h := by
    have he : V v = (fun i => if parts g i = 0 then rowF s i.val (if i.val < v.val then 0 else 1)
        else R i) := by
      funext i
      have hi : parts g i = 0 ↔ i.val < zeros g := ZcN g i
      simp only [V, hi]
    rw [he]
    exact (Zdg I (remOp H d s) s y g v.val).trans
      (Zdn I y g v.val (Finset.mem_filter.mp hv).2)
  calc
    A R = ∑ v ∈ Zdo g, geom y v.val * A (V v) := h0
    _ = ∑ v ∈ Zdo g, geom y v.val * ∑ h : State H d, Q v h :=
      Finset.sum_congr rfl fun v hv => congrArg (geom y v.val * ·) (h1 v hv)
    _ = ∑ h : State H d, ∑ v ∈ Zdo g, geom y v.val * Q v h := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun h _ => Zdp y h g (M h)
theorem Zdr {H d s : ℕ} (h : State H d) (i : Fin H) :
    remOp H d s (rowF s i.val (parts h i)) = rowF s i.val (parts h i) := by
  let p := rowF s i.val (parts h i)
  have hp : p.natDegree < H + d := by
    apply (natDegree_mul_le_of_le (natDegree_X_pow _).le (Zcn _ _)).trans_lt
    have := ZcL h i
    have := i.isLt
    omega
  change p - C (p.coeff (H + d) / _) * _ = p
  rw [coeff_eq_zero_of_natDegree_lt hp]
  simp
theorem Zds {H d s : ℕ} (_hs : 0 < s) (y : Zas) :
    gauge (H := H) (d := d) s y * ZbS s = ZbS s * Zbo s y := by
  ext h g : 1
  let I := (Zbe h).val
  rw [Zcz]
  change qInt s (-(H : ℤ) * d.choose 2) *
    rowAlt I (remOp H d s) (fun i => rowAct s y i.val (parts g i)) = _
  rw [Zdq, Finset.mul_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [ZcB]
  simp_rw [Zdr]
  change _ * (_ * (Matrix.submatrix (phi s j) id I).det) =
    _ * (Matrix.submatrix (phi s j) id I).det * _
  ring
end GaugeProof
theorem Zdt {H d s : ℕ} (g : State H d) (i : Fin H) (j : Fin (H + d))
    (h : (Zbe g).val i < j) : phi s g i j = 0 := by
  have hj : ZaY g i.rev + i.val < j.val := h
  rw [phi, Polynomial.coeff_X_pow_mul', if_pos (by omega)]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zcn _ _).trans_lt (by omega))
theorem Zdu {H d s : ℕ} (g : State H d) (i : Fin H) :
    phi s g i ((Zbe g).val i) ≠ 0 := by
  change ((Polynomial.X ^ i.val) * ZbR s (ZaY g i.rev)).coeff
    (ZaY g i.rev + i.val) ≠ 0
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_right, Zco]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zaw _ _)
theorem Zdv {H d s : ℕ} (h g : State H d) (i : Fin H)
    (hi : (Zbe g).val i < (Zbe h).val i) : ZbS s h g = 0 := by
  have hdet : ((phi s g).submatrix id (Zbe h).val).det = 0 := by
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    have hp : ∃ j, i ≤ j ∧ σ j ≤ i := by
      by_contra! hp
      have hsubset : (Finset.Ici i).image σ ⊆ Finset.Ioi i := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_Ioi.mpr (hp k (Finset.mem_Ici.mp hk))
      have hcard := Finset.card_le_card hsubset
      rw [Finset.card_image_of_injective _ σ.injective] at hcard
      have hlt : Finset.Ioi i ⊂ Finset.Ici i := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨Finset.Ioi_subset_Ici_self, fun heq => by
          have hm : i ∈ Finset.Ici i := Finset.mem_Ici.mpr le_rfl
          exact (lt_irrefl i) (Finset.mem_Ioi.mp (heq ▸ hm : i ∈ Finset.Ioi i))⟩
      exact (not_le_of_gt (Finset.card_lt_card hlt)) hcard
    obtain ⟨j, hij, hji⟩ := hp
    have hz : ((phi s g).submatrix id (Zbe h).val) (σ j) j = 0 := by
      exact Zdt g (σ j) _ (lt_of_le_of_lt ((Zbe g).prop.monotone hji)
        (lt_of_lt_of_le hi ((Zbe h).prop.monotone hij)))
    have hpzero : (∏ k : Fin H, ((phi s g).submatrix id (Zbe h).val) (σ k) k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hz
    rw [hpzero, smul_zero]
  simp [ZbS, hdet]
theorem Zdw {H d s : ℕ} (h : State H d) : ZbS s h h ≠ 0 := by
  let B := (phi s h).submatrix id (Zbe h).val
  have htri : B.IsLowerTriangular := by
    intro i j hij
    exact Zdt h i _ ((Zbe h).prop hij)
  change qInt s (-(H : ℤ) * d.choose 2) * B.det ≠ 0
  rw [B.det_of_isLowerTriangular htri]
  exact mul_ne_zero (Zaw _ _) (Finset.prod_ne_zero_iff.mpr
    (fun i _ => Zdu h i))
theorem Zdx {H d s : ℕ} (_hs : 0 < s) :
    (ZbS (H := H) (d := d) s).det ≠ 0 := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (State H d))]
  · simp only [Equiv.Perm.sign_one, Equiv.Perm.one_apply, one_smul]
    exact Finset.prod_ne_zero_iff.mpr (fun h _ => Zdw h)
  · intro σ _ hσ
    suffices ∃ g i, (Zbe g).val i < (Zbe (σ g)).val i from by
      obtain ⟨g, i, hi⟩ := this
      have hz : (∏ a : State H d, ZbS s (σ a) a) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ g) (Zdv (s := s) (σ g) g i hi)
      rw [hz, smul_zero]
    by_contra! h
    obtain ⟨g, hg⟩ : ∃ g, σ g ≠ g := by
      by_contra! hfix
      exact hσ (Equiv.ext hfix)
    have hne : (Zbe (σ g)).val ≠ (Zbe g).val :=
      fun heq => hg (Zbi.injective (Subtype.ext heq))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let w (a : State H d) := ((Zbe a).val i).val
    have hle (a : State H d) : w (σ a) ≤ w a := h a i
    have hlt : w (σ g) < w g := lt_of_le_of_ne (hle g) (fun heq => hi (Fin.ext heq))
    exact (ne_of_lt (Finset.sum_lt_sum (fun a _ => hle a) ⟨g, Finset.mem_univ g, hlt⟩))
      (Equiv.sum_comp σ w)
  · simp
theorem Zdy {H d s : ℕ} (hs : 0 < s) :
    IsUnit (ZbS (H := H) (d := d) s).det :=
  isUnit_iff_ne_zero.mpr (Zdx hs)
theorem Zdz {H d s : ℕ} (hs : 0 < s) (y : Zas) :
    Zbo (H := H) (d := d) s y * (ZbS s)⁻¹ = (ZbS s)⁻¹ * gauge s y := by
  let B := ZbS (H := H) (d := d) s
  let K := gauge (H := H) (d := d) s y
  let T := Zbo (H := H) (d := d) s y
  change T * B⁻¹ = B⁻¹ * K
  calc
    _ = B⁻¹ * (B * T) * B⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ (Zdy hs)]
    _ = B⁻¹ * (K * B) * B⁻¹ := by rw [Zds hs]
    _ = _ := by rw [← Matrix.mul_assoc B⁻¹ K B, Matrix.mul_nonsing_inv_cancel_right _ _ (Zdy hs)]
theorem ZdA (s d : ℕ) (a : ℤ) :
    (newton s d).eval (qInt s a) = Zcb s a d := by
  change Polynomial.evalRingHom (qInt s a) (newton s d) = _
  simp [newton, Zcb, ← Zau, add_comm]
theorem ZdB (s d : ℕ) (a : ℤ) :
    (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * qInt s (a * i)) = Zcb s a d := by
  simp_rw [← Zax]
  rw [← ZdA, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Zck s d))]
def point (s α j : ℕ) : Zas := qInt s (-(j : ℤ)) + qInt s (α + j : ℕ)
theorem ZdC (s α j : ℕ) :
    point s α j - point s α 0 =
      qInt s (-(j : ℤ)) * (1 - qInt s j) * (1 - qInt s (α + j : ℕ)) := by
  have h₁ : qInt s (-(j : ℤ)) * qInt s j = 1 := by rw [← Zau, neg_add_cancel, Zat]
  have h₂ : qInt s (-(j : ℤ)) * qInt s (α + j : ℕ) = qInt s α := by
    rw [← Zau, Nat.cast_add]
    congr 1
    ring
  calc
    _ = (qInt s (-(j : ℤ)) - 1) * (1 - qInt s (α + j : ℕ)) := by
      rw [sub_mul, mul_sub, mul_one, h₂, one_mul]
      simp only [point, Nat.add_zero, Nat.cast_zero, neg_zero, Zat]
      ring
    _ = _ := by
      congr 1
      rw [mul_sub, mul_one, h₁]
theorem ZdD (s α a b : ℕ) :
    point s α b - point s α a =
      qInt s (-(b : ℤ)) * (1 - qInt s ((b : ℤ) - a)) * (1 - qInt s (α + a + b : ℕ)) := by
  have h₁ : qInt s (-(b : ℤ)) * qInt s ((b : ℤ) - a) = qInt s (-(a : ℤ)) := by
    rw [← Zau]; congr 1; ring
  have h₂ : qInt s (-(b : ℤ)) * qInt s (α + a + b : ℕ) = qInt s (α + a : ℕ) := by
    rw [← Zau]; congr 1; push_cast; ring
  have h₃ : qInt s (-(a : ℤ)) * qInt s (α + a + b : ℕ) = qInt s (α + b : ℕ) := by
    rw [← Zau]; congr 1; push_cast; ring
  calc
    _ = (qInt s (-(b : ℤ)) - qInt s (-(a : ℤ))) * (1 - qInt s (α + a + b : ℕ)) := by
      rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, h₂, h₃]
      simp only [point]
      ring
    _ = _ := by
      congr 1
      rw [mul_sub, mul_one, h₁]
theorem ZdE (s α a : ℕ) : point s (α + 2) a = qInt s 1 * point s α (a + 1) := by
  simp only [point, mul_add, ← Zau]
  push_cast
  ring_nf
def ZdF (s α j r : ℕ) : Zas :=
  ∑ u ∈ Finset.range (r + 1), qInt s ((α : ℤ) * u + (2 * (u : ℤ) - r) * j)
theorem ZdG {s α j r : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ZdF s α j r =
      (qInt s (-(r : ℤ) * j) - qInt s ((r + 1 : ℤ) * α + (r + 2 : ℤ) * j)) /
        (1 - qInt s (α + 2 * j : ℕ)) := by
  have hx := Zaz hs (e := (α + 2 * j : ℕ)) (by exact_mod_cast
    (show 0 < α + 2 * j by omega))
  apply (eq_div_iff hx).mpr
  have hsums : ZdF s α j r =
      qInt s (-(r : ℤ) * j) * ∑ l ∈ Finset.range (r + 1), (qInt s (α + 2 * j : ℕ)) ^ l := by
    rw [ZdF, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Zax, ← Zau]
    congr 1
    push_cast
    ring
  have geom (x : Zas) (n : ℕ) : (∑ l ∈ Finset.range n, x ^ l) * (1 - x) = 1 - x ^ n := by
    rw [show 1 - x = -(x - 1) by ring, mul_neg, geom_sum_mul]
    ring
  rw [hsums, mul_assoc, geom]
  rw [mul_sub, mul_one, Zax, ← Zau]
  congr 2
  push_cast
  ring
theorem ZdH (s α j r : ℕ) :
    ZdF s (α + 2) j r = qInt s r * ZdF s α (j + 1) r := by
  unfold ZdF
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Zau]
  congr 1
  push_cast
  ring
theorem ZdI (s α j r : ℕ) :
    point s α j * ZdF s α j r = ZdF s α j (r + 1) +
      (if r = 0 then 0 else qInt s α * ZdF s α j (r - 1)) := by
  cases r with
  | zero => simp [point, ZdF, Zat, Finset.sum_range_succ]
  | succ r =>
    rw [if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, point, add_mul]
    unfold ZdF
    rw [Finset.sum_range_succ (n := r + 1 + 1), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have left : (∑ i ∈ Finset.range (r + 1 + 1),
        qInt s (-(j : ℤ)) * qInt s ((α : ℤ) * i + (2 * (i : ℤ) - (r + 1 : ℕ)) * j)) =
        ∑ i ∈ Finset.range (r + 1 + 1), qInt s ((α : ℤ) * i + (2 * (i : ℤ) - (r + 1 + 1 : ℕ)) * j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Zau]
      congr 1
      push_cast
      ring
    have right (i : ℕ) :
        qInt s (α + j : ℕ) * qInt s ((α : ℤ) * i + (2 * (i : ℤ) - (r + 1 : ℕ)) * j) =
          qInt s α * qInt s ((α : ℤ) * i + (2 * (i : ℤ) - r) * j) := by
      rw [← Zau, ← Zau]
      congr 1
      push_cast
      ring
    rw [left, Finset.sum_range_succ (n := r + 1)]
    simp_rw [right]
    have last : qInt s α * qInt s ((α : ℤ) * (r + 1 : ℕ) + (2 * (r + 1 : ℕ) - (r : ℤ)) * j) =
        qInt s ((α : ℤ) * (r + 1 + 1 : ℕ) + (2 * (r + 1 + 1 : ℕ) - (r + 1 + 1 : ℕ)) * j) := by
      rw [← Zau]
      congr 1
      push_cast
      ring
    rw [Finset.sum_range_succ (fun i => qInt s α *
      qInt s ((α : ℤ) * i + (2 * (i : ℤ) - r) * j)) (r + 1), last]
    ring
theorem ZdJ {H d s α j : ℕ} (hs : 0 < s) (hα : 0 < α) :
    (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * ZdF s α j (H + i)) =
      (qInt s (-(H : ℤ) * j) * Zcb s (-(j : ℤ)) d -
        qInt s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) * Zcb s (α + j : ℕ) d) /
        (1 - qInt s (α + 2 * j : ℕ)) := by
  have ex₁ (i : ℕ) : -(↑(H + i) : ℤ) * j = -(H : ℤ) * j + (-(j : ℤ)) * i := by
    push_cast
    ring
  have ex₂ (i : ℕ) : ((↑(H + i) : ℤ) + 1) * α + ((↑(H + i) : ℤ) + 2) * j =
      ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) + (↑(α + j) : ℤ) * i := by
    push_cast
    ring
  have fac₁ (i : ℕ) := Zau s (-(H : ℤ) * j) (-(j : ℤ) * i)
  have fac₂ (i : ℕ) := Zau s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) ((↑(α + j) : ℤ) * i)
  simp_rw [ZdG hs hα, ← mul_div_assoc, mul_sub, ex₁, ex₂, fac₁, fac₂]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have fact (a b : ℤ) :
      (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * (qInt s a * qInt s (b * i))) =
        qInt s a * Zcb s b d := by
    rw [← ZdB, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [fact, fact]
theorem ZdK {s α j r : ℕ} :
    (((s : ℤ) * (-(r : ℤ) * j) : ℤ) : WithTop ℤ) ≤ (ZdF s α j r).orderTop := by
  apply ZaC
  intro u _
  rw [Zav, WithTop.coe_le_coe]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg s)
  have h : (0 : ℤ) ≤ ((α : ℤ) + 2 * j) * u := by positivity
  linarith
def ZdL (H d α a l : ℕ) : ℤ :=
  (α : ℤ) * (H + 1) * l + (H + 1 : ℤ) * (d * l ^ 2 + 2 * a * l) +
    (a + d * l).choose 2 - a.choose 2
def ZdM (H d s α a l : ℕ) : Zas :=
  let j := a + d * l
  (-1 : Zas) ^ (d * l) * qInt s (ZdL H d α a l) *
    ((1 - qInt s (α + 2 * j : ℕ)) / (1 - qInt s (α + 2 * a : ℕ))) *
    (Zcb s (α + a : ℕ) (d * l) / Zcb s (a + 1 : ℕ) (d * l))
theorem ZdN (a b : ℕ) : (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ (a + b) 1, Nat.choose_succ_succ b 1,
      Nat.choose_one_right, Nat.choose_one_right, Nat.mul_succ, ih]
    simp only [show Nat.succ 1 = 2 by rfl]
    omega
theorem ZdO (d : ℕ) : 2 * (d.choose 2 : ℤ) = (d : ℤ) * (d - 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
    push_cast
    nlinarith
theorem ZdP (H d α a l : ℕ) :
    ZdL H d α a (l + 1) = ZdL H d α a l +
      ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * (a + d * l) + d.choose 2) := by
  unfold ZdL
  rw [show a + d * (l + 1) = a + d * l + d by ring, ZdN]
  push_cast
  ring
theorem ZdQ {H d s α a l : ℕ} (hs : 0 < s) (hα : 0 < α) :
    let j := a + d * l
    ZdM H d s α a (l + 1) =
      ZdM H d s α a l *
        ((-1 : Zas) ^ d * qInt s
          ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * j + d.choose 2)) *
        ((1 - qInt s (α + 2 * (j + d) : ℕ)) / (1 - qInt s (α + 2 * j : ℕ))) *
        (Zcb s (α + j : ℕ) d / Zcb s (j + 1 : ℕ) d) := by
  dsimp only
  rw [ZdM, ZdP, Zau, Nat.mul_succ, pow_add, Zce,
    Zce, ZdM]
  have ex₁ : ((↑(α + a) : ℤ) + (↑(d * l) : ℤ)) = (↑(α + (a + d * l)) : ℤ) := by
    push_cast
    ring
  have ex₂ : ((↑(a + 1) : ℤ) + (↑(d * l) : ℤ)) = (↑(a + d * l + 1) : ℤ) := by
    push_cast
    ring
  rw [ex₁, ex₂]
  have h₁ : 1 - qInt s (α + 2 * a : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₂ : 1 - qInt s (α + 2 * (a + d * l) : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₃ := Zch hs (a := (a + 1 : ℕ)) (by omega) (d * l)
  have h₄ := Zch hs (a := (a + d * l + 1 : ℕ)) (by omega) d
  simp only [Nat.cast_add, Nat.cast_mul] at h₁ h₂ h₃ h₄ ⊢
  field_simp [h₁, h₂, h₃, h₄]
  ring
theorem ZdR (H d α a l : ℕ) :
    ZdL H d (α + 2) a l + (d * l : ℕ) = ZdL H d α (a + 1) l := by
  unfold ZdL
  rw [show a + 1 + d * l = a + d * l + 1 by ring, Nat.choose_succ_succ' (a + d * l) 1,
    Nat.choose_succ_succ' a 1, Nat.choose_one_right, Nat.choose_one_right]
  push_cast
  ring
theorem ZdS {H d s α a l : ℕ} (hs : 0 < s) :
    ZdM H d s (α + 2) a l * (point s α (a + 1) - point s α 0) =
      ZdM H d s α (a + 1) l * (point s α (a + d * l + 1) - point s α 0) := by
  let L := d * l
  let j := a + L
  have eqExp : ZdL H d (α + 2) a l - (a + 1 : ℕ) =
      ZdL H d α (a + 1) l - (j + 1 : ℕ) := by
    have h := ZdR H d α a l
    dsimp [j, L]
    push_cast at h ⊢
    omega
  have ha : Zcb s (a + 1 : ℕ) L ≠ 0 := Zch hs (by omega) L
  have hb : Zcb s (a + 2 : ℕ) L ≠ 0 := Zch hs (by omega) L
  have hden : (1 - qInt s (a + 1 : ℕ)) / Zcb s (a + 1 : ℕ) L =
      (1 - qInt s (j + 1 : ℕ)) / Zcb s (a + 2 : ℕ) L := by
    have h := Zcf s (a + 1 : ℕ) L
    rw [show (↑(a + 1) : ℤ) + 1 = ↑(a + 2) by omega,
      show (↑(a + 1) : ℤ) + L = ↑(j + 1) by dsimp [j]; omega] at h
    field_simp [ha, hb]
    simpa only [mul_comm] using h
  have hnum : Zcb s (α + a + 2 : ℕ) L * (1 - qInt s (α + (a + 1) : ℕ)) =
      Zcb s (α + (a + 1) : ℕ) L * (1 - qInt s (α + (j + 1) : ℕ)) := by
    have h := Zcf s (α + (a + 1) : ℕ) L
    dsimp [j]
    push_cast at h ⊢
    ring_nf at h ⊢
    exact h
  have hscale := congrArg (qInt s) eqExp
  simp only [sub_eq_add_neg, Zau s (ZdL H d (α + 2) a l),
    Zau s (ZdL H d α (a + 1) l)] at hscale
  let common := ((-1 : Zas) ^ L) *
    (qInt s (ZdL H d (α + 2) a l) * qInt s (-(a + 1 : ℕ) : ℤ)) *
      ((1 - qInt s (α + 2 * (j + 1) : ℕ)) / (1 - qInt s (α + 2 * (a + 1) : ℕ)))
  calc
    _ = common * (Zcb s (α + a + 2 : ℕ) L * (1 - qInt s (α + (a + 1) : ℕ))) *
        ((1 - qInt s (a + 1 : ℕ)) / Zcb s (a + 1 : ℕ) L) := by
      rw [ZdM, ZdC]
      dsimp [common, j, L]
      push_cast
      ring
    _ = common * (Zcb s (α + (a + 1) : ℕ) L * (1 - qInt s (α + (j + 1) : ℕ))) *
        ((1 - qInt s (j + 1 : ℕ)) / Zcb s (a + 2 : ℕ) L) := by rw [hnum, hden]
    _ = _ := by
      rw [ZdM, ZdC]
      dsimp only [common]
      rw [hscale]
      dsimp [j, L]
      push_cast
      ring
theorem ZdT (H d α a l m : ℕ) :
    ZdL H d α a l + ZdL H d α (a + d * l) m = ZdL H d α a (l + m) := by
  unfold ZdL
  rw [show a + d * (l + m) = a + d * l + d * m by ring]
  push_cast
  ring
theorem ZdU {H d s α a l m : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ZdM H d s α a l * ZdM H d s α (a + d * l) m = ZdM H d s α a (l + m) := by
  dsimp only [ZdM]
  rw [← ZdT, Zau s (ZdL H d α a l)]
  simp only [Nat.mul_add d l m, pow_add]
  rw [Zce, Zce, show a + (d * l + d * m) = a + d * l + d * m by ring]
  have h₁ : 1 - qInt s (α + 2 * a : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₂ : 1 - qInt s (α + 2 * (a + d * l) : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₃ := Zch hs (a := (a + 1 : ℕ)) (by omega) (d * l)
  have h₄ := Zch hs (a := (a + d * l + 1 : ℕ)) (by omega) (d * m)
  have hx : (↑(α + a) : ℤ) + ↑(d * l) = ↑(α + (a + d * l)) := by push_cast; ring
  have hy : (↑(a + 1) : ℤ) + ↑(d * l) = ↑(a + d * l + 1) := by push_cast; ring
  rw [hx, hy]
  field_simp [h₁, h₂, h₃, h₄]
theorem ZdV {H d s α a l : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ZdM H d s α a l ≠ 0 := by
  unfold ZdM
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Zaw _ _)) ?_) ?_
  · exact div_ne_zero (Zaz hs (by omega)) (Zaz hs (by omega))
  · exact div_ne_zero (Zch hs (by omega) _) (Zch hs (by omega) _)
theorem ZdW {H d s α a l : ℕ} (hs : 0 < s) (hα : 0 < α) :
    (ZdM H d s α a l).orderTop = (((s : ℤ) * ZdL H d α a l : ℤ) : WithTop ℤ) := by
  have hi (j : ℕ) : (1 - qInt s (α + 2 * j : ℕ)).orderTop = 0 :=
    Zay hs (by exact_mod_cast (show 0 < α + 2 * j by omega))
  have hn : (Zcb s (α + a : ℕ) (d * l)).orderTop = 0 :=
    Zcg hs (by exact_mod_cast (show 0 < α + a by omega)) _
  have hd : (Zcb s (a + 1 : ℕ) (d * l)).orderTop = 0 :=
    Zcg hs (by exact_mod_cast Nat.succ_pos a) _
  unfold ZdM
  simp only [div_eq_mul_inv, HahnSeries.orderTop_mul, Zav, hi, hn, ZaA (hi a),
    ZaA hd, ZaB (by rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_one])]
  simp
def ZdX (H d s α a r l : ℕ) : Zas :=
  ZdM H d s α a l * ZdF s α (a + d * l) r
def ZdY (d a r : ℕ) : ℤ := (d : ℤ) * ((r : ℤ) + 1)^2 + r * a
theorem ZdZ (H d α a l : ℕ) :
    (d : ℤ) * (l : ℤ)^2 ≤ ZdL H d α a l := by
  have hc : a.choose 2 ≤ (a + d * l).choose 2 := Nat.choose_le_choose 2 (Nat.le_add_right _ _)
  have hc' : (a.choose 2 : ℤ) ≤ (a + d * l).choose 2 := by exact_mod_cast hc
  have hd : (0 : ℤ) ≤ (d : ℤ) * (l : ℤ)^2 := by positivity
  have h₁ : (d : ℤ) * (l : ℤ)^2 ≤ (H + 1 : ℤ) * ((d : ℤ) * (l : ℤ)^2) :=
    le_mul_of_one_le_left hd (by omega)
  have h₂ : (0 : ℤ) ≤ (H + 1 : ℤ) * (2 * (a : ℤ) * l) := by positivity
  have h₃ : (0 : ℤ) ≤ (α : ℤ) * (H + 1) * l := by positivity
  unfold ZdL
  linarith
theorem Zea {H d α a r : ℕ} (hd : 0 < d) (l : ℕ) :
    (l : ℤ) - ZdY d a r ≤ ZdL H d α a l - (r : ℤ) * (a + d * l : ℕ) := by
  have h₁ : (l : ℤ) ≤ (l : ℤ)^2 - (r : ℤ) * l + ((r : ℤ) + 1)^2 := by
    have hh : (0 : ℤ) ≤ (l : ℤ) * ((r : ℤ) + 1) := by positivity
    nlinarith [sq_nonneg ((l : ℤ) - ((r : ℤ) + 1))]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg d)
  have h₃ : (l : ℤ) ≤ (d : ℤ) * l :=
    le_mul_of_one_le_left (Int.natCast_nonneg l) (by omega)
  have h₄ := ZdZ H d α a l
  unfold ZdY
  push_cast
  linarith
theorem Zeb {H d s α a r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (l : ℕ) :
    ((((s : ℤ) * ((l : ℤ) - ZdY d a r)) : ℤ) : WithTop ℤ) ≤
      (ZdX H d s α a r l).orderTop := by
  rw [ZdX, HahnSeries.orderTop_mul, ZdW hs hα]
  refine le_trans ?_ (add_le_add_right ZdK _)
  rw [← WithTop.coe_add, WithTop.coe_le_coe, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa [neg_mul, sub_eq_add_neg] using
    (Zea (H := H) (α := α) (a := a) (r := r) hd l)) (Int.natCast_nonneg s)
theorem Zec {H d s α a r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    Set.IsPWO (⋃ l : ℕ, (ZdX H d s α a r l).support) ∧
      ∀ e, {l : ℕ | (ZdX H d s α a r l).coeff e ≠ 0}.Finite := by
  let C := ZdY d a r
  have low {e : ℤ} {l : ℕ} (he : (ZdX H d s α a r l).coeff e ≠ 0) :
      (s : ℤ) * ((l : ℤ) - C) ≤ e := by
    exact_mod_cast (le_trans (Zeb hd hs hα l)
      (HahnSeries.orderTop_le_of_coeff_ne_zero he))
  refine ⟨BddBelow.isWF ⟨-(s : ℤ) * C, ?_⟩ |>.isPWO, ?_⟩
  · intro e he
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp he
    have h₁ := low (show (ZdX H d s α a r l).coeff e ≠ 0 from hl)
    have h₂ : (0 : ℤ) ≤ (s : ℤ) * l := by positivity
    change -(s : ℤ) * C ≤ e
    linarith
  · intro e
    refine (Set.finite_Iic (e + (s : ℤ) * C).toNat).subset ?_
    intro l hl
    have h₁ := low hl
    have h₂ : (l : ℤ) ≤ (s : ℤ) * l :=
      le_mul_of_one_le_left (Int.natCast_nonneg l) (by omega)
    have h₃ : (l : ℤ) ≤ e + (s : ℤ) * C := by linarith
    change l ≤ (e + (s : ℤ) * C).toNat
    omega
def Zed (H d s α a r : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    HahnSeries.SummableFamily ℤ ℚ ℕ :=
  HahnSeries.SummableFamily.mk (ZdX H d s α a r)
    (Zec hd hs hα).1 (Zec hd hs hα).2
def moment (H d s α a r : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) : Zas :=
  (Zed H d s α a r hd hs hα).hsum
def Zee (H d s α : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    Matrix (Fin d) (Fin (H + d)) Zas :=
  fun a r => moment H d s α a.val r.val hd hs hα
def Zef (H d s α j : ℕ) : Zas :=
  qInt s (-(H + d : ℤ) * j) * Zcb s ((j : ℤ) + 1 - d) d /
    (1 - qInt s (α + 2 * j : ℕ))
def Zeg (H d s α a l : ℕ) : Zas :=
  ZdM H d s α a l * Zef H d s α (a + d * l)
theorem Zeh {H d s α a : ℕ} (ha : a < d) : Zef H d s α a = 0 := by
  have h : Zcb s ((a : ℤ) + 1 - d) d = 0 := by
    apply Finset.prod_eq_zero (i := d - 1 - a) (Finset.mem_range.mpr (by omega))
    rw [show (a : ℤ) + 1 - d + (↑(d - 1 - a) : ℤ) = 0 by omega, Zat, sub_self]
  simp [Zef, h]
theorem Zei (H d s α j : ℕ) :
    Zef H d s α j =
      ((-1 : Zas) ^ d * qInt s (-(d.choose 2 : ℤ)) *
        (qInt s (-(H : ℤ) * j) * Zcb s (-(j : ℤ)) d)) / (1 - qInt s (α + 2 * j : ℕ)) := by
  rw [Zef, Zcj s _ d]
  rw [show 1 - ((j : ℤ) + 1 - d) - d = -(j : ℤ) by ring]
  have hexp : -(d.choose 2 : ℤ) + -(H : ℤ) * j =
      -(H + d : ℤ) * j + ((d : ℤ) * ((j : ℤ) + 1 - d) + d.choose 2) := by
    nlinarith [ZdO d]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = (-1 : Zas) ^ d *
        (qInt s (-(H + d : ℤ) * j) * qInt s ((d : ℤ) * ((j : ℤ) + 1 - d) + d.choose 2)) *
          Zcb s (-(j : ℤ)) d * (1 - qInt s (α + 2 * j : ℕ))⁻¹ := by ring
    _ = _ := by rw [← Zau, ← hexp, Zau]; ring
theorem Zej {H d s α a l : ℕ} (hs : 0 < s) (hα : 0 < α) :
    let j := a + d * l
    Zeg H d s α a (l + 1) =
      ZdM H d s α a l *
        (((-1 : Zas) ^ d * qInt s (-(d.choose 2 : ℤ)) *
          (qInt s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) * Zcb s (α + j : ℕ) d)) /
            (1 - qInt s (α + 2 * j : ℕ))) := by
  dsimp only
  let j := a + d * l
  have hj : a + d * (l + 1) = j + d := by dsimp [j]; ring
  rw [Zeg, hj, ZdQ hs hα]
  change _ = ZdM H d s α a l *
    (((-1 : Zas) ^ d * qInt s (-(d.choose 2 : ℤ)) *
      (qInt s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) * Zcb s (α + j : ℕ) d)) /
        (1 - qInt s (α + 2 * j : ℕ)))
  rw [Zef, show (↑(j + d) : ℤ) + 1 - d = (↑(j + 1) : ℤ) by omega]
  have hexp : -(d.choose 2 : ℤ) + ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) =
      ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * j + d.choose 2) +
        (-(H + d : ℤ) * (↑(j + d) : ℤ)) := by
    push_cast
    nlinarith [ZdO d]
  have h₁ : 1 - qInt s (α + 2 * j : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₂ : 1 - qInt s (α + 2 * (j + d) : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₃ := Zch hs (a := (j + 1 : ℕ)) (by omega) d
  have hmon : qInt s (-(d.choose 2 : ℤ)) * qInt s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) =
      qInt s ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * j + d.choose 2) *
        qInt s (-(H + d : ℤ) * (↑(j + d) : ℤ)) := by
    simp only [← Zau, hexp]
  calc
    _ = (ZdM H d s α a l * ((-1 : Zas) ^ d) *
        (qInt s ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * j + d.choose 2) *
          qInt s (-(H + d : ℤ) * (↑(j + d) : ℤ)))) * Zcb s (α + j : ℕ) d /
          (1 - qInt s (α + 2 * j : ℕ)) := by
      simp only [j] at h₁ h₂ h₃ ⊢
      field_simp [h₁, h₂, h₃]
    _ = _ := by rw [← hmon]; ring
theorem Zek {H d s α a : ℕ} (hs : 0 < s) (hα : 0 < α) (l : ℕ) :
    ((-1 : Zas) ^ d * qInt s (-(d.choose 2 : ℤ))) *
        (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * ZdX H d s α a (H + i) l) =
      Zeg H d s α a l - Zeg H d s α a (l + 1) := by
  have hf : (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * ZdX H d s α a (H + i) l) =
      ZdM H d s α a l *
        ∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * ZdF s α (a + d * l) (H + i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by unfold ZdX; ring)
  rw [hf, ZdJ hs hα, Zej hs hα, Zeg,
    Zei]
  simp only [div_eq_mul_inv]
  ring
theorem Zel {H d s α a : ℕ} (ha : a < d) (hs : 0 < s) (hα : 0 < α)
    (l : ℕ) : (((s : ℤ) * ((l : ℤ) - ZdY d a (H + d)) : ℤ) : WithTop ℤ) ≤
      (Zeg H d s α a l).orderTop := by
  by_cases hl : l = 0
  · subst l
    simp [Zeg, Zeh ha]
  have hx : (0 : ℤ) < (↑(a + d * l) : ℤ) + 1 - d := by
    have hm : d ≤ d * l := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hl)
    omega
  have hy : (0 : ℤ) < (↑(α + 2 * (a + d * l)) : ℤ) := by omega
  rw [Zeg, Zef, div_eq_mul_inv, HahnSeries.orderTop_mul,
    HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ZdW hs hα, Zav,
    Zcg hs hx, ZaA (Zay hs hy), add_zero, add_zero,
    ← WithTop.coe_add, WithTop.coe_le_coe, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg s)
  have h := Zea (H := H) (α := α) (a := a) (r := H + d) (Nat.zero_lt_of_lt ha) l
  simpa only [Nat.cast_add, sub_eq_add_neg, neg_mul] using h
theorem Zem {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i *
      moment H d s α a.val (H + i) hd hs hα) = 0 := by
  let c := ((-1 : Zas) ^ d) * qInt s (-(d.choose 2 : ℤ))
  let f : HahnSeries.SummableFamily ℤ ℚ ℕ :=
    ∑ i ∈ Finset.range (d + 1),
      (c * (newton s d).coeff i) • Zed H d s α a.val (H + i) hd hs hα
  have hsum : f.hsum = c * ∑ i ∈ Finset.range (d + 1), (newton s d).coeff i *
      moment H d s α a.val (H + i) hd hs hα := by
    let linearSum : HahnSeries.SummableFamily ℤ ℚ ℕ →ₗ[Zas] Zas := HahnSeries.SummableFamily.lsum
    change linearSum f = _
    dsimp only [f]
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((c * (newton s d).coeff i) • Zed H d s α a.val (H + i) hd hs hα).hsum = _
    rw [HahnSeries.SummableFamily.hsum_smul, mul_assoc]
    rfl
  have hterm (l : ℕ) : f l = Zeg H d s α a.val l - Zeg H d s α a.val (l + 1) := by
    let evaluate : HahnSeries.SummableFamily ℤ ℚ ℕ →+ Zas :=
      { toFun := fun v => v l, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change evaluate f = _
    dsimp only [f]
    rw [map_sum, ← Zek hs hα l, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (((c * (newton s d).coeff i) • Zed H d s α a.val (H + i) hd hs hα) l) = _
    rw [HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul]
    change (c * (newton s d).coeff i) * ZdX H d s α a.val (H + i) l = _
    rw [mul_assoc]
  have hzero : f.hsum = 0 := by
    ext e
    let C := ZdY d a.val (H + d)
    let N : ℕ := (e + (s : ℤ) * C).toNat + 1
    have vanish (l : ℕ) (hl : N ≤ l) : (Zeg H d s α a.val l).coeff e = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le ?_ (Zel a.isLt hs hα l)
      rw [WithTop.coe_lt_coe]
      have h₁ : (l : ℤ) ≤ (s : ℤ) * l := le_mul_of_one_le_left (Int.natCast_nonneg l) (by omega)
      have h₂ : e + (s : ℤ) * C < l := by dsimp [N] at hl; omega
      change e < (s : ℤ) * ((l : ℤ) - C)
      linarith
    have hfin : {l | (f l).coeff e ≠ 0} ⊆ (Finset.range N : Set ℕ) := by
      intro l hl
      by_contra h
      have hN : N ≤ l := by simpa using h
      apply hl
      rw [hterm, HahnSeries.coeff_sub, vanish l hN, vanish (l + 1) (by omega), sub_self]
    rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hfin, HahnSeries.coeff_zero]
    simp only [hterm, HahnSeries.coeff_sub]
    have htel (g : ℕ → ℚ) (m : ℕ) : (∑ l ∈ Finset.range m, (g l - g (l + 1))) = g 0 - g m := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htel (fun l => (Zeg H d s α a.val l).coeff e) N, vanish N le_rfl]
    simp [Zeg, Zeh a.isLt]
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (Zaw _ _)
  exact (mul_eq_zero.mp (hsum.symm.trans hzero)).resolve_left hc
theorem Zen {H d s α a r l : ℕ} (hs : 0 < s) :
    (point s α (a + 1) - point s α 0) * ZdX H d s (α + 2) a r l =
      qInt s r * (point s α (a + d * l + 1) - point s α 0) * ZdX H d s α (a + 1) r l := by
  unfold ZdX
  rw [ZdH, show a + 1 + d * l = a + d * l + 1 by ring]
  linear_combination (qInt s r * ZdF s α (a + d * l + 1) r) *
    (ZdS (H := H) (d := d) (α := α) (a := a) (l := l) hs)
def Zeo {d : ℕ} (hd : 0 < d) (a : Fin d) : Fin d :=
  if h : a.val + 1 < d then ⟨a.val + 1, h⟩ else ⟨0, hd⟩
def Zep (H d s α : ℕ) (a : Fin d) : Zas :=
  (point s α (a.val + 1) - point s α 0) *
    if a.val + 1 < d then 1 else ZdM H d s α 0 1
theorem Zeq {H d s α : ℕ} (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    Zep H d s α a ≠ 0 := by
  rw [Zep, ZdC]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Zaw _ _) ?_) ?_) ?_
  · exact Zaz hs (by omega)
  · exact Zaz hs (by omega)
  · split_ifs
    · exact one_ne_zero
    · exact ZdV hs hα
def Zer (H d s α a r : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    HahnSeries.SummableFamily ℤ ℚ ℕ :=
  qInt s r • (Zed H d s α a (r + 1) hd hs hα +
    (if r = 0 then 0 else qInt s α • Zed H d s α a (r - 1) hd hs hα) -
    (1 + qInt s α) • Zed H d s α a r hd hs hα)
theorem Zes {H d s α a r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α)
    (l : ℕ) : Zer H d s α a r hd hs hα l =
      qInt s r * (point s α (a + d * l) - point s α 0) * ZdX H d s α a r l := by
  have hpoint : point s α 0 = 1 + qInt s α := by simp [point, Zat]
  unfold Zer
  rw [hpoint]
  have hv (r : ℕ) : Zed H d s α a r hd hs hα l = ZdX H d s α a r l := rfl
  have eval (x : Zas) (f : HahnSeries.SummableFamily ℤ ℚ ℕ) : (x • f) l = x * f l :=
    HahnSeries.of_symm_smul_of_eq_mul
  have sub (f g : HahnSeries.SummableFamily ℤ ℚ ℕ) : (f - g) l = f l - g l := rfl
  simp only [eval, sub, HahnSeries.SummableFamily.add_apply, hv]
  have hrec := ZdI s α (a + d * l) r
  by_cases h : r = 0
  · simp only [if_pos h, HahnSeries.SummableFamily.zero_apply, add_zero] at hrec ⊢
    simp only [ZdX]
    linear_combination -(qInt s r * ZdM H d s α a l) * hrec
  · simp only [if_neg h, eval, hv] at hrec ⊢
    simp only [ZdX]
    linear_combination -(qInt s r * ZdM H d s α a l) * hrec
theorem Zet {f g : HahnSeries.SummableFamily ℤ ℚ ℕ}
    (h : ∀ l : ℕ, f l = g (l + 1)) : g.hsum = g 0 + f.hsum := by
  ext e
  obtain ⟨M, hM⟩ := (g.finite_co_support e).bddAbove
  have hg : {l | (g l).coeff e ≠ 0} ⊆ (Finset.range (M + 1) : Set ℕ) := by
    intro l hl
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hM hl))
  have hf : {l | (f l).coeff e ≠ 0} ⊆ (Finset.range M : Set ℕ) := by
    intro l hl
    change (f l).coeff e ≠ 0 at hl
    rw [h] at hl
    exact Finset.mem_range.mpr (hM hl)
  rw [HahnSeries.coeff_add, HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hg,
    HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hf, Finset.sum_range_succ', add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun l _ => by rw [h])
theorem Zeu {f g : HahnSeries.SummableFamily ℤ ℚ ℕ}
    (hz : g 0 = 0) (h : ∀ l : ℕ, f l = g (l + 1)) : f.hsum = g.hsum := by
  rw [Zet h, hz, zero_add]
theorem Zev {H d s α r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    Zep H d s α a * moment H d s (α + 2) a.val r hd hs (by omega) =
      (Zer H d s α (Zeo hd a).val r hd hs hα).hsum := by
  let f := Zep H d s α a • Zed H d s (α + 2) a.val r hd hs (by omega)
  have hf (l : ℕ) : f l = Zep H d s α a * ZdX H d s (α + 2) a.val r l := rfl
  change _ = _
  rw [moment, ← HahnSeries.SummableFamily.hsum_smul]
  change f.hsum = _
  by_cases h : a.val + 1 < d
  · congr 1
    apply HahnSeries.SummableFamily.ext
    intro l
    rw [hf, Zep, if_pos h, mul_one, Zen hs, Zes]
    simp only [Zeo, dif_pos h]
    rw [show a.val + 1 + d * l = a.val + d * l + 1 by omega]
  · have ha : a.val + 1 = d := by have := a.isLt; omega
    apply Zeu
    · rw [Zes]
      simp [Zeo, h]
    · intro l
      rw [hf, Zep, if_neg h, mul_right_comm, Zen hs, Zes]
      have hb := ZdU (H := H) (d := d) (a := 0) (l := 1) (m := l) hs hα
      have hj : a.val + d * l + 1 = 0 + d * (l + 1) := by
        rw [show a.val + d * l + 1 = a.val + 1 + d * l by omega, ha]
        ring
      have hh : ((Zeo hd a).val : ℕ) = 0 := by simp [Zeo, h]
      rw [hh, hj, ha]
      simp only [ZdX, mul_one, zero_add] at hb ⊢
      rw [Nat.add_comm l 1, ← hb]
      ring
theorem Zew (H d s : ℕ) :
    (ZbU H d s).coeff (H + d) = (-1 : Zas) ^ d * qInt s (d.choose 2) := by
  rw [ZbU, Nat.add_comm H d, Polynomial.coeff_X_pow_mul, Zcm]
theorem Zex {H d s : ℕ} (y : Zas) {r : ℕ} (hr : r < H + d) :
    (ZbV H d s y r).degree < (H + d : ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ (H + d)).mpr
  intro i hi
  dsimp only [ZbV]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  by_cases h : i = H + d
  · subst i
    have htop : (ZbU H d s).coeff (H + d) ≠ 0 := by
      rw [Zew]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zaw _ _)
    rw [div_mul_cancel₀ _ htop, sub_self]
  · have h₁ : (ZbT s y r).coeff i = 0 := by
      have h₁ : r + 1 ≠ i := by omega
      have h₂ : r - 1 ≠ i := by omega
      have h₃ : r ≠ i := by omega
      rw [ZbT, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add]
      split_ifs <;> simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm h₁),
        if_neg (Ne.symm h₂), if_neg (Ne.symm h₃), Polynomial.coeff_zero, mul_zero, add_zero, sub_zero]
    have h₂ : (ZbU H d s).coeff i = 0 := by
      have hi' : H ≤ i := by omega
      rw [ZbU, Polynomial.coeff_X_pow_mul', if_pos hi']
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zck s d).trans_lt (by omega))
    rw [h₁, h₂, mul_zero, sub_zero]
def Zey (u : ℕ → Zas) : Polynomial Zas →ₗ[Zas] Zas :=
  Polynomial.lsum fun i => LinearMap.mulRight Zas (u i)
theorem Zez (u : ℕ → Zas) {n : ℕ} (p : Polynomial Zas)
    (hp : p.degree < n) : Zey u p = ∑ i : Fin n, p.coeff i.val * u i.val :=
  (Polynomial.sum_fin _ (fun _ => zero_mul _) hp).symm
theorem ZeA (u : ℕ → Zas) (c : Zas) (n : ℕ) :
    Zey u (Polynomial.C c * Polynomial.X ^ n) = c * u n := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  simp [Zey, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
def ZeB (H d s α : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    Polynomial Zas →ₗ[Zas] Zas :=
  Zey fun r => moment H d s α a.val r hd hs hα
theorem ZeC {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d)
    (r : ℕ) (c : Zas) :
    ZeB H d s α hd hs hα a (Polynomial.monomial r c) =
      c * moment H d s α a.val r hd hs hα := by
  simp [ZeB, Zey, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
theorem ZeD {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d)
    (r : ℕ) (c : Zas) :
    ZeB H d s α hd hs hα a (Polynomial.C c * Polynomial.X ^ r) =
      c * moment H d s α a.val r hd hs hα := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, ZeC]
theorem ZeE {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d)
    (c : Zas) (p : Polynomial Zas) :
    ZeB H d s α hd hs hα a (Polynomial.C c * p) =
      c * ZeB H d s α hd hs hα a p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
theorem ZeF {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    ZeB H d s α hd hs hα a (ZbU H d s) = 0 := by
  have hx := Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (Zck s d))
  rw [ZbU, hx, Finset.mul_sum, map_sum, ← Zem hd hs hα a]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, ← pow_add, ZeD]
theorem ZeG {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d)
    (r : ℕ) (y : Zas) :
    ZeB H d s α hd hs hα a (ZbV H d s y r) =
      ZeB H d s α hd hs hα a (ZbT s y r) := by
  simp only [ZbV, map_sub, ZeE, ZeF, mul_zero, sub_zero]
theorem ZeH {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α)
    (a : Fin d) (r : ℕ) :
    ZeB H d s α hd hs hα a (ZbT s (qInt s α) r) =
      (Zer H d s α a.val r hd hs hα).hsum := by
  unfold ZbT Zer
  rw [ZeE, map_sub, map_add, HahnSeries.SummableFamily.hsum_smul,
    HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_add,
    HahnSeries.SummableFamily.hsum_smul]
  have hp (u : ℕ) : ZeB H d s α hd hs hα a (Polynomial.X ^ u) =
      moment H d s α a.val u hd hs hα := by
    rw [show (Polynomial.X : Polynomial Zas) ^ u = Polynomial.C 1 * Polynomial.X ^ u by simp,
      ZeD, one_mul]
  rw [ZeE, hp, hp]
  split_ifs <;> simp [hp, moment, ZeE, HahnSeries.SummableFamily.hsum_smul,
    HahnSeries.of_symm_smul_of_eq_mul]
theorem ZeI {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    Matrix.diagonal (Zep H d s α) * Zee H d s (α + 2) hd hs (by omega) =
      (Zee H d s α hd hs hα).submatrix (Zeo hd) id * ZbY H d s (qInt s α) := by
  apply Matrix.ext
  intro a r
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  change Zep H d s α a * moment H d s (α + 2) a.val r.val hd hs (by omega) = _
  rw [Zev hd hs hα a, ← ZeH hd hs hα,
    ← ZeG hd hs hα]
  let p := ZbV H d s (qInt s α) r.val
  have hp := Zex (s := s) (qInt s α) r.isLt
  have heval : ZeB H d s α hd hs hα (Zeo hd a) p =
      ∑ i : Fin (H + d), p.coeff i.val * moment H d s α (Zeo hd a).val i.val hd hs hα := by
    unfold ZeB
    exact Zez _ _ hp
  rw [heval]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
def ZeJ {d : ℕ} (x : Fin d → Zas) : Zas :=
  ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i)
theorem ZeK {d : ℕ} (x : Fin (d + 1) → Zas) :
    ZeJ x = (∏ i : Fin d, (x i.succ - x 0)) * ZeJ (fun i => x i.succ) := by
  unfold ZeJ
  simp_rw [Finset.prod_filter]
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.prod_univ_succ]
    simp
theorem ZeL {d : ℕ} (x : Fin (d + 1) → Zas) :
    ZeJ x = ZeJ (fun i => x i.castSucc) * ∏ i : Fin d, (x (Fin.last d) - x i.castSucc) := by
  unfold ZeJ
  simp_rw [Finset.prod_filter]
  rw [Fin.prod_univ_castSucc, show (∏ j : Fin (d + 1),
        (if Fin.last d < j then x j - x (Fin.last d) else 1)) = 1 from
      Finset.prod_eq_one (fun j _ => if_neg (not_lt_of_ge (Fin.le_last j))), mul_one,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc]
  simp
theorem ZeM {d : ℕ} (x : Fin d → Zas) (c : Zas) :
    ZeJ (fun i => c * x i) = c ^ d.choose 2 * ZeJ x := by
  induction d with
  | zero => simp [ZeJ]
  | succ d ih =>
    rw [ZeK, ZeK x, ih]
    simp_rw [← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Nat.choose_succ_succ d 1, Nat.choose_one_right, pow_add]
    ring
theorem ZeN (d s α : ℕ) :
    ZeJ (fun a : Fin d => point s (α + 2) a.val) *
      (∏ a : Fin d, (point s α (a.val + 1) - point s α 0)) =
    ZeJ (fun a : Fin d => point s α a.val) * qInt s (d.choose 2 : ℕ) *
      (∏ a : Fin d, (point s α d - point s α a.val)) := by
  let x (a : Fin (d + 1)) := point s α a.val
  have hv := (ZeK x).symm.trans (ZeL x)
  simp only [x, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
  simp_rw [ZdE, ZeM, Zax, one_mul]
  linear_combination qInt s (d.choose 2 : ℕ) * hv
theorem ZeO {H d s α : ℕ} (hd : 0 < d) :
    (∏ a, Zep H d s α a) =
      (∏ a : Fin d, (point s α (a.val + 1) - point s α 0)) * ZdM H d s α 0 1 := by
  unfold Zep
  rw [Finset.prod_mul_distrib]
  congr 1
  cases d with
  | zero => omega
  | succ d =>
    rw [Fin.prod_univ_castSucc]
    have h (a : Fin d) : a.val + 1 < d + 1 := Nat.succ_lt_succ a.isLt
    simp [h]
def ZeP (d s α : ℕ) : Zas :=
  ∏ a ∈ Finset.range (d + 1), (ZaG s (α + d + a) 2)⁻¹
theorem ZeQ {d s α : ℕ} (hs : 0 < s) :
    ZeP d s α = ZeP d s (α + 2) *
      ∏ a ∈ Finset.range (d + 1), (1 - qInt s (α + d + a : ℕ))⁻¹ := by
  unfold ZeP
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [ZaK hs (by decide), mul_inv_rev, show α + d + a + 2 = α + 2 + d + a by omega]
def ZeR (d s α : ℕ) : Zas :=
  ZeP d s α / ZeJ (fun a : Fin d => point s α a.val)
theorem ZeS {d s α : ℕ} (hs : 0 < s) (hα : 0 < α) : ZeR d s α ≠ 0 := by
  unfold ZeR ZeP ZeJ
  apply div_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun a _ => inv_ne_zero (ZaL hs (by omega))
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij := (Finset.mem_filter.mp hj).2
    rw [ZdD]
    exact mul_ne_zero (mul_ne_zero (Zaw _ _) (Zaz hs (by omega)))
      (Zaz hs (by omega))
theorem ZeT {d s α : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ZeJ (fun a : Fin d => point s α a.val) ≠ 0 := by
  intro h
  apply ZeS (d := d) hs hα
  simp [ZeR, h]
theorem ZeU (d s α : ℕ) :
    (∏ a : Fin d, (point s α d - point s α a.val)) =
      qInt s (-(d : ℤ) * d) * Zcb s 1 d * Zcb s (α + d : ℕ) d := by
  have h₁ : (∏ a : Fin d, (1 - qInt s ((d : ℤ) - a.val))) = Zcb s 1 d := by
    rw [Fin.prod_univ_eq_prod_range (fun a : ℕ => 1 - qInt s ((d : ℤ) - a)) d,
      ← Finset.prod_range_reflect, Zcb]
    apply Finset.prod_congr rfl
    intro a ha
    have h := Finset.mem_range.mp ha
    rw [show (d : ℤ) - (↑(d - 1 - a) : ℤ) = 1 + a by omega]
  have h₂ : (∏ a : Fin d, (1 - qInt s (α + a.val + d : ℕ))) = Zcb s (α + d : ℕ) d := by
    rw [Fin.prod_univ_eq_prod_range (fun a : ℕ => 1 - qInt s (α + a + d : ℕ)) d]
    simp [Zcb, Nat.cast_add, add_comm, add_left_comm, add_assoc]
  simp_rw [ZdD, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Zax, h₁, h₂]
def stack {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (G : Matrix (Fin d) (Fin (H + d)) Zas) : Matrix (Fin (H + d)) (Fin (H + d)) Zas :=
  (Matrix.fromRows F G).submatrix finSumFinEquiv.symm id
def ZeV {H N : ℕ} (f : Fin H → Fin N) : Matrix (Fin H) (Fin N) Zas :=
  Matrix.of fun i j => if f i = j then 1 else 0
theorem ZeW {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) (K : Matrix (Fin (H + d)) (Fin (H + d)) Zas) :
    stack F M * K = stack (F * K) (M * K) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, stack, Matrix.submatrix_apply, id_eq]
  cases h : (finSumFinEquiv.symm i : Fin H ⊕ Fin d) <;> simp [h, Matrix.mul_apply]
theorem ZeX {H N : ℕ} (f : Fin H → Fin N) (K : Matrix (Fin N) (Fin N) Zas) :
    ZeV f * K = K.submatrix f id := by
  apply Matrix.ext
  intro i j
  simp [ZeV, Matrix.mul_apply, Matrix.submatrix_apply]
theorem ZeY {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack F M).det = ∑ f : Fin H → Fin (H + d),
      (∏ i, F i (f i)) * (stack (ZeV f) M).det := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  have hdet (G : Matrix (Fin H) (Fin (H + d)) Zas) :
      (stack G M).det = ∑ σ : Equiv.Perm (Fin (H + d)),
        ((Equiv.Perm.sign σ : ℤ) : Zas) *
          ((∏ i : Fin H, G i (σ (e (Sum.inl i)))) *
            (∏ j : Fin d, M j (σ (e (Sum.inr j))))) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    simp [Matrix.transpose_apply, stack, e]
  simp_rw [hdet, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  let g (i : Fin H) := σ (e (Sum.inl i))
  have hprod (f : Fin H → Fin (H + d)) :
      (∏ i, ZeV f i (g i)) = if f = g then 1 else 0 := by
    by_cases h : f = g
    · subst f
      simp [ZeV]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact if_neg hi
  change _ = ∑ f : Fin H → Fin (H + d), (∏ i, F i (f i)) *
    (((Equiv.Perm.sign σ : ℤ) : Zas) *
      ((∏ i, ZeV f i (g i)) * (∏ j : Fin d, M j (σ (e (Sum.inr j))))))
  simp_rw [hprod]
  rw [Finset.sum_eq_single g]
  · simp [g, mul_assoc, mul_left_comm, mul_comm]
  · intro f _ hf
    simp [hf]
  · simp
theorem ZeZ {H d : ℕ} (f : Fin H → Fin (H + d))
    (M : Matrix (Fin d) (Fin (H + d)) Zas) (σ : Equiv.Perm (Fin H)) :
    (stack (ZeV (f ∘ σ)) M).det =
      ((Equiv.Perm.sign σ : ℤ) : Zas) * (stack (ZeV f) M).det := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let π := e.permCongr (σ.sumCongr (Equiv.refl (Fin d)))
  have heq : stack (ZeV (f ∘ σ)) M = (stack (ZeV f) M).submatrix π id := by
    apply Matrix.ext
    intro i j
    rcases e.surjective i with ⟨i, rfl⟩
    cases i <;> simp [π, stack, e, ZeV, Equiv.permCongr_apply, Equiv.Perm.sumCongr]
  rw [heq, Matrix.det_permute]
  dsimp only [π]
  rw [Equiv.Perm.sign_permCongr]
  rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one]
theorem Zfa {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack F M).det = ∑ h : State H d, (F.submatrix id (Zbe h).val).det *
      (stack (ZeV (Zbe h).val) M).det := by
  rw [ZeY, ZaP]
  · let e := Equiv.ofBijective (@Zbe H d) Zbi
    refine Finset.sum_bij (fun f hf => e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
    · simp
    · intro a ha b hb heq
      exact congrArg Subtype.val (e.symm.injective heq)
    · intro h _
      refine ⟨(Zbe h).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Zbe h).prop⟩, ?_⟩
      exact e.symm_apply_apply h
    · intro f hf
      have hfe : (Zbe (e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩)).val = f :=
        congrArg Subtype.val (e.apply_symm_apply ⟨f, (Finset.mem_filter.mp hf).2⟩)
      have hF : (F.submatrix id f).det = ∑ σ : Equiv.Perm (Fin H),
          ((Equiv.Perm.sign σ : ℤ) : Zas) * ∏ i, F i (f (σ i)) := by
        rw [← Matrix.det_transpose, Matrix.det_apply']
        rfl
      rw [hfe, hF, Finset.sum_mul]
      simp_rw [ZeZ, Function.comp_apply]
      apply Finset.sum_congr rfl
      intro σ _
      ring
  · intro f hf
    obtain ⟨i, j, hij, heq⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
      contrapose! hf
      exact fun i j h => by by_contra hne; exact hf i j hne h
    have hz : (stack (ZeV f) M).det = 0 := by
      let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
      apply Matrix.det_zero_of_row_eq (i := e (Sum.inl i)) (j := e (Sum.inl j))
        (e.injective.ne (Sum.inl_injective.ne hij))
      funext k
      simp [stack, e, ZeV, heq]
    rw [hz, mul_zero]
theorem Zfb {H d : ℕ} (I : ZaR H (H + d)) (x : Fin (H + d)) :
    x ∈ Set.range (Zbk I) ↔ x ∉ Set.range I.val := by
  unfold Zbk
  rw [Finset.range_orderEmbOfFin]
  simp [Zbj, Finset.mem_image, Set.mem_range]
def Zfc {H d : ℕ} (I : ZaR H (H + d)) : Fin H ⊕ Fin d ≃ Fin (H + d) :=
  Equiv.ofBijective (Sum.elim I.val (Zbk I)) (by
    constructor
    · intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (I.prop.injective h)
        | inr j =>
          exact False.elim ((Zfb I _).mp ⟨j, h.symm⟩ ⟨i, rfl⟩)
      | inr i =>
        cases y with
        | inl j =>
          exact False.elim ((Zfb I _).mp ⟨i, rfl⟩ ⟨j, h.symm⟩)
        | inr j => exact congrArg Sum.inr ((Zbk I).injective h)
    · intro x
      by_cases hx : x ∈ Set.range I.val
      · obtain ⟨i, hi⟩ := hx
        exact ⟨Sum.inl i, hi⟩
      · obtain ⟨j, hj⟩ := (Zfb I _).mpr hx
        exact ⟨Sum.inr j, hj⟩)
theorem Zfd {H d : ℕ} (I : ZaR H (H + d)) (i : Fin H) :
    Zfc I (Sum.inl i) = I.val i := rfl
theorem Zfe {H d : ℕ} (I : ZaR H (H + d)) (i : Fin d) :
    Zfc I (Sum.inr i) = Zbk I i := rfl
theorem Zff {H d : ℕ} (I : ZaR H (H + d)) (i : Fin H) :
    (∑ j : Fin d, if Zbk I j < I.val i then 1 else 0) = (I.val i).val - i.val := by
  have hcount {N : ℕ} (j : Fin N) : (∑ k : Fin N, if k < j then 1 else 0) = j.val := by
    rw [Finset.sum_boole, Finset.filter_gt_eq_Iio]
    exact Fin.card_Iio j
  let w (j : Fin (H + d)) : ℕ := if j < I.val i then 1 else 0
  have hleft (j : Fin H) : w (Zfc I (Sum.inl j)) = if j < i then 1 else 0 := by
    dsimp only [w]
    rw [Zfd]
    exact if_congr I.prop.lt_iff_lt rfl rfl
  have hright (j : Fin d) : w (Zfc I (Sum.inr j)) =
      if Zbk I j < I.val i then 1 else 0 := rfl
  have h := Equiv.sum_comp (Zfc I) w
  rw [Fintype.sum_sum_type] at h
  simp_rw [hleft, hright] at h
  have hs : i.val + (∑ j : Fin d, if Zbk I j < I.val i then 1 else 0) =
      (I.val i).val := by
    rw [← hcount i, h]
    exact hcount (I.val i)
  rw [← hs, Nat.add_sub_cancel_left]
theorem Zfg {H d : ℕ} (h : State H d) :
    Equiv.Perm.sign (finSumFinEquiv.symm.trans (Zfc (Zbe h))) =
      (-1 : ℤˣ) ^ (∑ i : Fin H, ZaY h i) := by
  let I := Zbe h
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let σ : Equiv.Perm (Fin (H + d)) := e.symm.trans (Zfc I)
  let p (a b : Fin (H + d)) : ℤˣ := if σ a < σ b then 1 else -1
  have hl (i : Fin H) : σ (e (Sum.inl i)) = I.val i := by simp [σ, Zfd]
  have hr (j : Fin d) : σ (e (Sum.inr j)) = Zbk I j := by simp [σ, Zfe]
  have e_left_lt_right (i : Fin H) (j : Fin d) : e (Sum.inl i) < e (Sum.inr j) := by
    change i.val < H + j.val
    have := i.isLt
    omega
  have hright (j : Fin d) : (∏ b ∈ Finset.Ioi (e (Sum.inr j)), p (e (Sum.inr j)) b) = 1 := by
    apply Finset.prod_eq_one
    intro b hb
    have hlt := Finset.mem_Ioi.mp hb
    obtain ⟨b, rfl⟩ := e.surjective b
    cases b with
    | inl i => exact (not_lt_of_gt (e_left_lt_right i j) hlt).elim
    | inr k =>
      dsimp only [p]
      rw [hr, hr, if_pos ((Zbk I).strictMono (by exact Nat.lt_of_add_lt_add_left hlt))]
  have hleft (i : Fin H) : (∏ b ∈ Finset.Ioi (e (Sum.inl i)), p (e (Sum.inl i)) b) =
      (-1 : ℤˣ) ^ ZaY h i.rev := by
    let R : Fin d → Fin (H + d) := fun j => e (Sum.inr j)
    have hR : Function.Injective R := e.injective.comp Sum.inr_injective
    have hsubset : Finset.univ.image R ⊆ Finset.Ioi (e (Sum.inl i)) := by
      intro b hb
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_Ioi.mpr (e_left_lt_right i j)
    rw [← Finset.prod_subset hsubset, Finset.prod_image (fun _ _ _ _ heq => hR heq)]
    · have hp (j : Fin d) : p (e (Sum.inl i)) (R j) =
          (-1 : ℤˣ) ^ (if Zbk I j < I.val i then (1 : ℕ) else 0) := by
        have hne : Zbk I j ≠ I.val i :=
          fun h => (Zfb I _).mp ⟨j, rfl⟩ ⟨i, h.symm⟩
        change p (e (Sum.inl i)) (e (Sum.inr j)) = _
        dsimp only [p]
        rw [hl, hr]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt, hlt.not_gt]
        · simp [hgt, hgt.not_gt]
      simp_rw [hp, Finset.prod_pow_eq_pow_sum, Zff]
      congr 1
      change ZaY h i.rev + i.val - i.val = _
      omega
    · intro b hb hnot
      have hlt := Finset.mem_Ioi.mp hb
      obtain ⟨b, rfl⟩ := e.surjective b
      cases b with
      | inl j =>
        dsimp only [p]
        rw [hl, hl, if_pos (I.prop (by exact hlt))]
      | inr j => exact (hnot (Finset.mem_image_of_mem R (Finset.mem_univ j))).elim
  change σ.sign = _
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, ← Equiv.prod_comp e, Fintype.prod_sum_type]
  change (∏ i : Fin H, ∏ b ∈ Finset.Ioi (e (Sum.inl i)), p (e (Sum.inl i)) b) *
    (∏ j : Fin d, ∏ b ∈ Finset.Ioi (e (Sum.inr j)), p (e (Sum.inr j)) b) = _
  simp_rw [hleft, hright, Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
  exact congrArg (fun m => (-1 : ℤˣ) ^ m) (Equiv.sum_comp Fin.revPerm (ZaY h))
def Zfh {H d : ℕ} (h : State H d) : Zas :=
  (-1 : Zas) ^ (∑ i : Fin H, ZaY h i)
def Zfi {H d : ℕ} (M : Matrix (Fin d) (Fin (H + d)) Zas) : State H d → Zas :=
  fun h => Zfh h * (M.submatrix id (Zbk (Zbe h))).det
theorem Zfj {H d : ℕ} (h : State H d) (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack (ZeV (Zbe h).val) M).det = Zfi M h := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let I := Zbe h
  let σ : Equiv.Perm (Fin (H + d)) := e.symm.trans (Zfc I)
  let S := stack (ZeV I.val) M
  let D := M.submatrix id (Zbk I)
  let C := M.submatrix id I.val
  have hσ (a : Fin H ⊕ Fin d) : σ (e a) = Zfc I a := by simp [σ]
  have hB : (S.submatrix id σ).submatrix e e = Matrix.fromBlocks 1 0 C D := by
    apply Matrix.ext
    intro x y
    simp only [Matrix.submatrix_apply, id_eq, S, stack, show finSumFinEquiv.symm (e x) = x
      from e.symm_apply_apply x, hσ]
    cases x <;> cases y <;> simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, C, D, Matrix.submatrix_apply, id_eq, Zfd, Zfe,
      ZeV, Matrix.of_apply, Matrix.one_apply, I.prop.injective.eq_iff, Matrix.zero_apply]
    exact if_neg fun heq => ((Zfb I _).mp ⟨_, heq.symm⟩ ⟨_, rfl⟩)
  have hdet : Zfh h * S.det = D.det := by
    have hsign : ((Equiv.Perm.sign σ : ℤ) : Zas) = Zfh h := by
      rw [show σ.sign = _ from Zfg h]
      simp [Zfh]
    rw [← hsign, ← Matrix.det_permute', ← Matrix.det_submatrix_equiv_self e, hB,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hsq : Zfh h * Zfh h = 1 := by
    simp only [Zfh, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  change S.det = Zfh h * D.det
  rw [← hdet, ← mul_assoc, hsq, one_mul]
theorem Zfk {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack F M).det = ∑ h : State H d,
      (F.submatrix id (Zbe h).val).det * Zfi M h := by
  rw [Zfa]
  simp_rw [Zfj]
def Zfl (H d s α : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α)
    (h : State H d) : Zas :=
  ZeR d s α * Zfi (Zee H d s α hd hs hα) h
theorem Zfm {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) (ρ : Fin d → Zas) :
    (stack F (Matrix.diagonal ρ * M)).det = (∏ a, ρ a) * (stack F M).det := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let w (i : Fin (H + d)) : Zas := Sum.elim (fun _ => 1) ρ (e.symm i)
  have heq : stack F (Matrix.diagonal ρ * M) = Matrix.diagonal w * stack F M := by
    apply Matrix.ext
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    cases i <;> simp [stack, w, Matrix.diagonal_mul, e]
  rw [heq, Matrix.det_mul, Matrix.det_diagonal, ← Equiv.prod_comp e, Fintype.prod_sum_type]
  simp [w]
theorem Zfn {d : ℕ} (hd : 0 < d) (a : Fin d) :
    Zeo hd a = finRotate d a := by
  cases d with
  | zero => exact (Nat.lt_irrefl 0 hd).elim
  | succ n =>
    by_cases h : a.val < n
    · have ha : a = ⟨a.val, h.trans_le n.le_succ⟩ := Fin.ext rfl
      conv_rhs => arg 2; rw [ha]
      rw [finRotate_of_lt h]
      unfold Zeo
      rw [dif_pos (Nat.succ_lt_succ h)]
    · have ha : a = Fin.last n := Fin.ext (by
        have := a.isLt
        simp only [Fin.val_last]
        omega)
      subst a
      rw [finRotate_last]
      simp [Zeo, Fin.val_last]
theorem Zfo {H d : ℕ} (hd : 0 < d)
    (F : Matrix (Fin H) (Fin (H + d)) Zas) (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack F (M.submatrix (Zeo hd) id)).det =
      (-1 : Zas) ^ (d - 1) * (stack F M).det := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let σ := e.permCongr (Equiv.Perm.sumCongr (Equiv.refl (Fin H)) (finRotate d))
  have heq : stack F (M.submatrix (Zeo hd) id) = (stack F M).submatrix σ id := by
    apply Matrix.ext
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    cases i <;> simp [stack, σ, e, Equiv.permCongr_apply, Equiv.Perm.sumCongr, Zfn]
  rw [heq, Matrix.det_permute]
  dsimp only [σ]
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul,
    sign_finRotate]
  simp
theorem Zfp {H d : ℕ} (hd : 0 < d)
    (K : Matrix (Fin (H + d)) (Fin (H + d)) Zas)
    (M M' : Matrix (Fin d) (Fin (H + d)) Zas) (ρ : Fin d → Zas)
    (hstep : Matrix.diagonal ρ * M' = M.submatrix (Zeo hd) id * K) :
    (∏ a, ρ a) • (ZbZ K).mulVec (Zfi M') =
      (((-1 : Zas) ^ (d - 1)) * K.det) • Zfi M := by
  funext h
  let F := K.submatrix (Zbe h).val id
  let S := ZeV (Zbe h).val
  change (∏ a, ρ a) * (∑ g : State H d, (F.submatrix id (Zbe g).val).det *
    Zfi M' g) =
      (((-1 : Zas) ^ (d - 1)) * K.det) * Zfi M h
  rw [← Zfk, ← Zfm, hstep, ← Zfj h M]
  change (stack (K.submatrix (Zbe h).val id) (M.submatrix (Zeo hd) id * K)).det =
    (((-1 : Zas) ^ (d - 1)) * K.det) * (stack S M).det
  rw [← ZeX, ← ZeW, Matrix.det_mul, Zfo hd]
  ring
theorem Zfq {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) Zas)
    (hcorner : M (Fin.last n) (Fin.last n) ≠ 0) :
    M.det = M (Fin.last n) (Fin.last n) *
      (Matrix.of fun i j : Fin n => M i.castSucc j.castSucc -
        M i.castSucc (Fin.last n) * (M (Fin.last n) j.castSucc / M (Fin.last n) (Fin.last n))).det := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let a := M (Fin.last n) (Fin.last n)
  let A := M.submatrix Fin.castSucc Fin.castSucc
  let B : Matrix (Fin n) (Fin 1) Zas := Matrix.of fun i _ => M i.castSucc (Fin.last n)
  let C : Matrix (Fin 1) (Fin n) Zas := Matrix.of fun _ j => M (Fin.last n) j.castSucc
  let D : Matrix (Fin 1) (Fin 1) Zas := Matrix.of fun _ _ => a
  let Dinv : Matrix (Fin 1) (Fin 1) Zas := Matrix.of fun _ _ => a⁻¹
  have h₁ (i : Fin n) : e (Sum.inl i) = i.castSucc := rfl
  have h₂ (i : Fin 1) : e (Sum.inr i) = Fin.last n := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hblocks : M.submatrix e e = Matrix.fromBlocks A B C D := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [A, B, C, D, a, h₁, h₂, Matrix.submatrix_apply, Matrix.fromBlocks]
  have ha : a ≠ 0 := hcorner
  letI : Invertible D :=
    ⟨Dinv, by
      apply Matrix.ext
      intro i j
      have hij : i = j := Subsingleton.elim _ _
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, if_pos hij]
      exact inv_mul_cancel₀ ha, by
      apply Matrix.ext
      intro i j
      have hij : i = j := Subsingleton.elim _ _
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, if_pos hij]
      exact mul_inv_cancel₀ ha⟩
  rw [← Matrix.det_submatrix_equiv_self e M, hblocks, Matrix.det_fromBlocks₂₂, Matrix.det_fin_one]
  congr 1
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  rw [show ⅟D = Dinv by rfl]
  simp [A, B, C, Dinv, a, Matrix.mul_apply, Fin.sum_univ_one, div_eq_mul_inv,
    mul_assoc, mul_comm, mul_left_comm]
theorem Zfr {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) Zas)
    (weights : Fin (n + 1) → Zas) (h₀ : weights 0 = 1)
    (hzero : ∀ j : Fin n, (∑ i, weights i * M i j.castSucc) = 0) :
    M.det = (-1 : Zas) ^ n * (∑ i, weights i * M i (Fin.last n)) *
      (M.submatrix Fin.succ Fin.castSucc).det := by
  let W := M.updateRow 0 (∑ i, weights i • M i)
  have hW : W.det = M.det := by rw [show W = _ by rfl, Matrix.det_updateRow_sum, h₀, one_smul]
  have hrow (j : Fin (n + 1)) : W 0 j = ∑ i, weights i * M i j := by
    simp [W, Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply]
  have hsub : W.submatrix Fin.succ Fin.castSucc = M.submatrix Fin.succ Fin.castSucc := by
    apply Matrix.ext
    intro i j
    simp [W, Matrix.submatrix_apply, Matrix.updateRow_ne, Fin.succ_ne_zero]
  rw [← hW, Matrix.det_succ_row_zero, Finset.sum_eq_single (Fin.last n)]
  · rw [Fin.val_last, Fin.succAbove_last, hsub, hrow]
  · intro j _ hne
    have hj : j.val < n := by
      by_contra hh
      have hval : j.val = n := by have := j.isLt; omega
      exact hne (Fin.ext (by simpa only [Fin.val_last] using hval))
    let i : Fin n := ⟨j.val, hj⟩
    have hei : i.castSucc = j := Fin.ext rfl
    rw [hrow, ← hei, hzero i, mul_zero, zero_mul]
  · simp
theorem Zfs {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    (ZbY H d s (qInt s α)).det =
      (-1 : Zas) ^ (H + 1) *
        qInt s ((α : ℤ) * (H + 1) + (H + d).choose 2 - d.choose 2) *
        Zcb s (α + 1 : ℕ) (d - 1) := by
  let n := H + d
  let y := qInt s α
  let u (r : ℕ) := ZdF s α 0 r
  let J := Zey u
  let P := ZbU H d s
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) Zas := fun i j =>
    if j.val < n then (ZbT s y j.val).coeff i.val else P.coeff i.val
  have hJ (c : Zas) (r : ℕ) : J (Polynomial.C c * Polynomial.X ^ r) = c * u r :=
    ZeA u c r
  have hX (r : ℕ) : J (Polynomial.X ^ r) = u r := by simpa using hJ 1 r
  have hC (c : Zas) (p : Polynomial Zas) : J (Polynomial.C c * p) = c * J p := by
    rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  have hraw (r : ℕ) : J (ZbT s y r) = 0 := by
    rw [ZbT, hC, map_sub, map_add, hX, hJ]
    apply mul_eq_zero_of_right
    rw [sub_eq_zero]
    have hrec := ZdI s α 0 r
    have hp : point s α 0 = 1 + y := by simp [point, Zat, y]
    rw [hp] at hrec
    by_cases hr : r = 0
    · simpa only [hr, if_true, map_zero, u] using hrec.symm
    · simpa only [if_neg hr, hJ, u, y] using hrec.symm
  have hP : J P = -(qInt s ((H + 1 : ℤ) * α) * Zcb s (α + 1 : ℕ) (d - 1)) := by
    have hp := Polynomial.as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (Zck s d))
    have hsum : J P = ∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * u (H + i) := by
      dsimp only [P, ZbU]
      conv_lhs => rw [hp, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm, ← pow_add, hJ]
    have hzero : Zcb s 0 d = 0 := by
      cases d with
      | zero => omega
      | succ d => simp [Zcd, Zat]
    have hshift : Zcb s (α : ℤ) d = (1 - qInt s α) * Zcb s (α + 1 : ℕ) (d - 1) := by
      conv_lhs => arg 3; rw [show d = d - 1 + 1 by omega]
      rw [Zcd, Nat.cast_add, Nat.cast_one]
    rw [hsum]
    dsimp only [u]
    rw [ZdJ hs hα]
    simp only [Nat.cast_zero, Int.mul_zero, mul_zero, add_zero, neg_zero, Zat,
      hzero, zero_sub, Nat.mul_zero, Nat.add_zero, hshift]
    have hnon : (1 - qInt s α) ≠ 0 := Zaz hs (by omega)
    field_simp [hnon] <;> ring
  have hrel : (P.coeff n) = (-1 : Zas) ^ d * qInt s (d.choose 2) := Zew H d s
  have hCorner : P.coeff n ≠ 0 := by
    rw [hrel]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zaw _ _)
  have hM (i : Fin (n + 1)) (j : Fin n) :
      M i j.castSucc = (ZbT s y j.val).coeff i.val := if_pos j.isLt
  have hLast (i : Fin (n + 1)) : M i (Fin.last n) = P.coeff i.val := if_neg (lt_irrefl _)
  have hdet₁ : M.det = P.coeff n * (ZbY H d s y).det := by
    rw [Zfq _ (by simpa [hLast] using hCorner), hLast, Fin.val_last]
    congr 1
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, hLast, hM, Fin.val_last, Fin.val_castSucc, ZbY,
      ZbV, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    ring
  have hdet₂ : M.det = (-1 : Zas) ^ n * J P * qInt s (n.choose 2) := by
    have hu₀ : u 0 = 1 := by simp [u, ZdF, Zat]
    have hf (p : Polynomial Zas) (hp : p.degree < (n + 1 : ℕ)) :
        (∑ i : Fin (n + 1), u i.val * p.coeff i.val) = J p := by
      rw [Zez u p hp]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have hz (j : Fin n) : (∑ i : Fin (n + 1), u i.val * M i j.castSucc) = 0 := by
      simp only [hM]
      rw [hf, hraw]
      exact (Polynomial.degree_lt_iff_coeff_zero _ (n + 1)).mpr fun i hi =>
        ZbW y (by have := j.isLt; omega)
    rw [Zfr M (fun i => u i.val) hu₀ hz, show (∑ i : Fin (n + 1), u i.val * M i (Fin.last n)) = J P by
      simp only [hLast]
      apply hf
      apply (Polynomial.degree_lt_iff_coeff_zero _ (n + 1)).mpr
      intro i hi
      dsimp only [P, ZbU]
      rw [Polynomial.coeff_X_pow_mul', if_pos (by dsimp [n] at hi; omega)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zck s d).trans_lt (by dsimp [n] at hi; omega))]
    have htri : (M.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := by
      intro i j hij
      rw [Matrix.submatrix_apply, hM]
      exact ZbW y (Nat.succ_lt_succ hij)
    rw [Matrix.det_of_isUpperTriangular htri]
    simp only [Matrix.submatrix_apply, hM, Fin.val_succ, ZbX]
    have powSum {ι : Type} (S : Finset ι) (w : ι → ℤ) :
        (∏ i ∈ S, qInt s (w i)) = qInt s (∑ i ∈ S, w i) := by
      induction S using Finset.induction_on with
      | empty => simp [Zat]
      | @insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Zau]
    have hSum : (∑ i : Fin n, i.val) = n.choose 2 := by
      calc
        _ = ∑ i ∈ Finset.range n, i := Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n
        _ = _ := by rw [Finset.sum_range_id, Nat.choose_two_right]
    rw [powSum, ← Nat.cast_sum, hSum]
  apply mul_left_cancel₀ hCorner
  rw [← hdet₁, hdet₂, hP, hrel]
  have hsign : (-1 : Zas) ^ n = (-1) ^ d * (-1) ^ H := by rw [← pow_add]; simp [n, Nat.add_comm]
  have hexp : qInt s ((α : ℤ) * (H + 1)) * qInt s (n.choose 2) =
      qInt s (d.choose 2) * qInt s ((α : ℤ) * (H + 1) + (H + d).choose 2 - d.choose 2) := by
    simp only [← Zau]
    congr 1
    dsimp [n]
    ring
  rw [hsign, pow_succ, show (H + 1 : ℤ) * α = (α : ℤ) * (H + 1) by ring]
  linear_combination -((-1 : Zas) ^ d * (-1 : Zas) ^ H * Zcb s (α + 1 : ℕ) (d - 1)) * hexp
theorem Zft {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    ZeR d s α * ∏ a, Zep H d s α a =
      ZeR d s (α + 2) * (-1 : Zas) ^ d *
        qInt s ((α + d : ℤ) * (H + 1) - d) * Zcb s (α + 1 : ℕ) (d - 1) := by
  let U := ZeP d s α
  let U' := ZeP d s (α + 2)
  let D := ZeJ (fun a : Fin d => point s α a.val)
  let D' := ZeJ (fun a : Fin d => point s (α + 2) a.val)
  let V := ∏ a : Fin d, (point s α (a.val + 1) - point s α 0)
  let V' := ∏ a : Fin d, (point s α d - point s α a.val)
  let Q := Zcb s (α + d : ℕ) (d + 1)
  let w := ZdM H d s α 0 1
  let E : ℤ := ((α + d : ℤ) * (H + 1) - d)
  let e : ℤ := ((α + d : ℤ) * (H + 1) + d.choose 2)
  let B := qInt s (d.choose 2 : ℕ)
  have hU : U = U' * Q⁻¹ := by
    dsimp only [U, U', Q]
    rw [ZeQ hs, Finset.prod_inv_distrib, Zcb]
    simp only [Nat.cast_add]
  have hV : V / D = B * V' / D' := by
    apply (div_eq_div_iff (ZeT hs hα)
      (ZeT hs (show 0 < α + 2 by omega))).2
    have h : D' * V = D * B * V' := ZeN d s α
    linear_combination h
  have he : ZdL H d α 0 1 = e := by simp [ZdL, e]; ring
  have hw : w = (-1 : Zas) ^ d * qInt s e * ((1 - qInt s (α + 2 * d : ℕ)) /
      (1 - qInt s α)) * (Zcb s (α : ℤ) d / Zcb s 1 d) := by
    simp only [w, ZdM, Nat.mul_one, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.cast_one, he]
  have hpow : B * qInt s e * qInt s (-(d : ℤ) * d) = qInt s E := by
    dsimp only [B]
    rw [← Zau, ← Zau]
    congr 1
    dsimp [e, E]
    nlinarith [ZdO d]
  have hcancel : B * V' * w / Q = (-1 : Zas) ^ d * qInt s E * Zcb s (α + 1 : ℕ) (d - 1) := by
    dsimp only [V', Q]
    rw [ZeU, hw, Zcc]
    have hs₁ (α : ℕ) (h : 0 < α) : 1 - qInt s α ≠ 0 := Zaz hs (by exact_mod_cast h)
    have hs₂ : Zcb s 1 d ≠ 0 := Zch hs (by omega) d
    have hs₃ : Zcb s (α + d : ℕ) d ≠ 0 := Zch hs (by omega) d
    have hinner : Zcb s (α : ℤ) d =
        (1 - qInt s α) * Zcb s (α + 1 : ℕ) (d - 1) := by
      conv_lhs => arg 3; rw [show d = d - 1 + 1 by omega]
      rw [Zcd, Nat.cast_add, Nat.cast_one]
    rw [hinner]
    simp only [Nat.cast_add, Nat.cast_mul] at hs₃ ⊢
    rw [show (α : ℤ) + d + d = (α : ℤ) + 2 * d by ring, ← hpow]
    have hF : 1 - qInt s ((α : ℤ) + 2 * d) ≠ 0 := Zaz hs (by omega)
    field_simp [hs₁ α hα, hF, hs₂, hs₃] <;> ring
  rw [ZeO hd]
  change (U / D) * (V * w) = U' / D' * (-1 : Zas) ^ d * qInt s E * _
  calc
    _ = U * (V / D) * w := by ring
    _ = (U' / D') * (B * V' * w / Q) := by rw [hU, hV]; ring
    _ = _ := by rw [hcancel]; ring
theorem Zfu {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    Zfl H d s α hd hs hα =
      (gauge s (qInt s α)).mulVec (Zfl H d s (α + 2) hd hs (by omega)) := by
  let K := ZbY H d s (qInt s α)
  let ρ := Zep H d s α
  let γ := (-1 : Zas) ^ H * qInt s (-(H.choose 2 : ℤ))
  let M := Zee H d s α hd hs hα
  let M' := Zee H d s (α + 2) hd hs (by omega)
  let P := ∏ a, ρ a
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => Zeq hs hα a
  have hstep := Zfp hd K M M' ρ (ZeI hd hs hα)
  let D := (-1 : Zas) ^ (d - 1) * K.det
  have hnorm : ZeR d s α * P = γ * ZeR d s (α + 2) * D := by
    have hsign : (-1 : Zas) ^ H * (-1 : Zas) ^ (d - 1) * (-1 : Zas) ^ (H + 1) = (-1) ^ d := by
      rw [← pow_add, ← pow_add, show H + (d - 1) + (H + 1) = d + 2 * H by omega, pow_add, pow_mul]
      norm_num
    have hexp : -(H.choose 2 : ℤ) + ((α : ℤ) * (H + 1) + (H + d).choose 2 - d.choose 2) =
        ((α + d : ℤ) * (H + 1) - d) := by rw [ZdN H d]; push_cast; ring
    have hq := Zau s (-(H.choose 2 : ℤ))
      ((α : ℤ) * (H + 1) + (H + d).choose 2 - d.choose 2)
    rw [hexp] at hq
    dsimp only [P, ρ, D, K, γ]
    rw [Zft hd hs hα, Zfs hd hs hα]
    rw [← hsign, hq]
    ring
  change ZeR d s α • Zfi M =
    (γ • ZbZ K).mulVec (ZeR d s (α + 2) • Zfi M')
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
  funext h
  change ZeR d s α * Zfi M h =
    γ * (ZeR d s (α + 2) * (ZbZ K).mulVec (Zfi M') h)
  have hm : P * (ZbZ K).mulVec (Zfi M') h = D * Zfi M h := by
    exact congrFun hstep h
  apply mul_left_cancel₀ hP
  calc
    _ = (ZeR d s α * P) * Zfi M h := by ring
    _ = _ := by rw [hnorm, ← mul_assoc γ, mul_assoc (γ * ZeR d s (α + 2)), ← hm]; ring
def Near (f : ℕ → Zas) (x : Zas) : Prop :=
  ∀ B : ℤ, ∀ᶠ a in Filter.atTop, (B : WithTop ℤ) ≤ (f a - x).orderTop
theorem Zfv (a : Zas) : Near (fun _ => a) a := by
  intro B
  exact Filter.Eventually.of_forall fun _ => by simp
theorem Zfw (x : Zas) : ∃ b : ℤ, (b : WithTop ℤ) ≤ x.orderTop := by
  by_cases h : x = 0
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr h)
    exact ⟨b, hb.le⟩
theorem Zfx {f : ℕ → Zas} {x : Zas} (hf : Near f x) :
    ∃ b : ℤ, ∀ᶠ a in Filter.atTop, (b : WithTop ℤ) ≤ (f a).orderTop := by
  obtain ⟨b, hb⟩ := Zfw x
  refine ⟨b, ?_⟩
  filter_upwards [hf b] with a ha
  rw [← sub_add_cancel (f a) x]
  exact (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
theorem Zfy {f g : ℕ → Zas} {x y : Zas} (hf : Near f x) (hg : Near g y) :
    Near (fun a => f a + g a) (x + y) := by
  intro B
  filter_upwards [hf B, hg B] with a ha hb
  rw [add_sub_add_comm]
  exact (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
theorem Zfz {f g : ℕ → Zas} {x y : Zas} (hf : Near f x) (hg : Near g y) :
    Near (fun a => f a * g a) (x * y) := by
  obtain ⟨c, hc⟩ := Zfw x
  obtain ⟨d, hd⟩ := Zfx hg
  intro B
  filter_upwards [hf (B - d), hg (B - c), hd] with a ha hb he
  have h₁ := (add_le_add ha he).trans
    (HahnSeries.orderTop_add_le_mul (x := f a - x) (y := g a))
  have h₂ := (add_le_add hc hb).trans
    (HahnSeries.orderTop_add_le_mul (x := x) (y := g a - y))
  rw [← WithTop.coe_add, sub_add_cancel] at h₁
  rw [← WithTop.coe_add, show c + (B - c) = B by ring] at h₂
  rw [show f a * g a - x * y = (f a - x) * g a + x * (g a - y) by ring]
  exact (le_min h₁ h₂).trans HahnSeries.min_orderTop_le_orderTop_add
theorem ZfA {x : Zas} {u : ℤ} (hx : x ≠ 0) (hu : x.orderTop = u) :
    (x⁻¹).orderTop = ((-u : ℤ) : WithTop ℤ) := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr (inv_ne_zero hx))
  have hh := HahnSeries.orderTop_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, HahnSeries.orderTop_one, hu, ← hv, ← WithTop.coe_add] at hh
  have hsum : (0 : ℤ) = u + v := WithTop.coe_injective hh
  rw [← hv, show v = -u by omega]
theorem ZfB {f : ℕ → Zas} {x : Zas} (hf : Near f x) (hx : x ≠ 0) :
    Near (fun a => (f a)⁻¹) x⁻¹ := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hx)
  intro B
  filter_upwards [hf (u + 1), hf (B + 2 * u)] with a h₁ h₂
  have hh : (f a).orderTop = (u : WithTop ℤ) := by
    rw [show f a = x + (f a - x) by ring]
    refine (HahnSeries.orderTop_add_eq_left ?_).trans hu.symm
    rw [← hu]
    exact (WithTop.coe_lt_coe.mpr (by omega : u < u + 1)).trans_le h₁
  have hn : f a ≠ 0 := HahnSeries.orderTop_ne_top.mp (hh.trans_ne WithTop.coe_ne_top)
  rw [show (f a)⁻¹ - x⁻¹ = -(f a - x) * (f a)⁻¹ * x⁻¹ by
    field_simp [hx, hn]; ring, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, HahnSeries.orderTop_neg,
    ZfA hn hh, ZfA hx hu.symm]
  have h₃ := add_le_add_right (add_le_add_right h₂ ((-u : ℤ) : WithTop ℤ)) ((-u : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_add, ← WithTop.coe_add, show -u + (-u + (B + 2 * u)) = B by ring] at h₃
  simpa only [add_comm, add_assoc, add_left_comm] using h₃
theorem ZfC {ι : Type*} (S : Finset ι) (f : ι → ℕ → Zas) (x : ι → Zas)
    (h : ∀ i ∈ S, Near (f i) (x i)) : Near (fun a => ∑ i ∈ S, f i a) (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Zfv 0
  | @insert t S ht ih =>
    simp only [Finset.sum_insert ht]
    exact Zfy (h t (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem ZfD {ι : Type*} (S : Finset ι) (f : ι → ℕ → Zas) (x : ι → Zas)
    (h : ∀ i ∈ S, Near (f i) (x i)) : Near (fun a => ∏ i ∈ S, f i a) (∏ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Zfv 1
  | @insert t S ht ih =>
    simp only [Finset.prod_insert ht]
    exact Zfz (h t (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem ZfE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ → Matrix ι ι Zas} {A : Matrix ι ι Zas}
    (h : ∀ i j, Near (fun a => M a i j) (A i j)) : Near (fun a => (M a).det) A.det := by
  simp_rw [Matrix.det_apply']
  exact ZfC _ _ _ fun π _ =>
    Zfz (Zfv _) (ZfD _ _ _ fun j _ => h (π j) j)
theorem ZfF {f : ℕ → Zas} {x : Zas} (hf : Near f x) :
    Near (fun a => f (a + 1)) x := by
  intro B
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf B)
  exact Filter.eventually_atTop.mpr ⟨N, fun a ha => hN (a + 1) (by omega)⟩
theorem ZfG {f : ℕ → Zas} {x y : Zas} (hx : Near f x) (hy : Near f y) : x = y := by
  by_contra hne
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr (sub_ne_zero.mpr hne))
  have he : ∀ᶠ a : ℕ in Filter.atTop, ((u + 1 : ℤ) : WithTop ℤ) ≤ (x - y).orderTop := by
    filter_upwards [hx (u + 1), hy (u + 1)] with a ha hb
    have hh : ((u + 1 : ℤ) : WithTop ℤ) ≤ (-(f a - x)).orderTop := by
      rwa [HahnSeries.orderTop_neg]
    rw [show x - y = -(f a - x) + (f a - y) by ring]
    exact (le_min hh hb).trans HahnSeries.min_orderTop_le_orderTop_add
  have hh := he.exists
  obtain ⟨a, ha⟩ := hh
  rw [← hu, WithTop.coe_le_coe] at ha
  omega
theorem ZfH {s : ℕ} (hs : 0 < s) (C B : ℤ) :
    ∀ᶠ a : ℕ in Filter.atTop, (B : WithTop ℤ) ≤
      (((s : ℤ) * (2 * (a : ℤ) + 2 - C) : ℤ) : WithTop ℤ) := by
  refine Filter.eventually_atTop.mpr ⟨(max B 0 + C).toNat, fun a ha => ?_⟩
  have hA : max B 0 + C ≤ (a : ℤ) := by omega
  rw [WithTop.coe_le_coe]
  exact (show B ≤ 2 * (a : ℤ) + 2 - C by omega).trans
    (le_mul_of_one_le_left (by omega) (by exact_mod_cast hs))
theorem ZfI {f : ℕ → Zas} {x : Zas} (hf : Near f x) :
    Near (fun a => -f a) (-x) := by
  intro B
  filter_upwards [hf B] with a ha
  rw [show -f a - -x = -(f a - x) by ring, HahnSeries.orderTop_neg]
  exact ha
theorem ZfJ {s : ℕ} (hs : 0 < s) {f : ℕ → Zas} {x : Zas} (C : ℤ)
    (h : ∀ a : ℕ, ((((s : ℤ) * (2 * (a : ℤ) + 2 - C)) : ℤ) : WithTop ℤ) ≤ (f a - x).orderTop) :
    Near f x := by
  intro B
  filter_upwards [ZfH hs C B] with a ha
  exact ha.trans (h a)
theorem ZfK {H d s α a r l : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α)
    (hl : 0 < l) :
    ((((s : ℤ) * ((α : ℤ) - ZdY d a r)) : ℤ) : WithTop ℤ) ≤
      (ZdX H d s α a r l).orderTop := by
  rw [ZdX, HahnSeries.orderTop_mul, ZdW hs hα]
  refine le_trans ?_ (add_le_add_right ZdK _)
  rw [← WithTop.coe_add, WithTop.coe_le_coe, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg s)
  have hloss := Zea (H := H) (α := 0) (a := a) (r := r) hd l
  have he : ZdL H d α a l = ZdL H d 0 a l + (α : ℤ) * (H + 1) * l := by
    unfold ZdL; push_cast; ring
  rw [he]
  have ha : (α : ℤ) ≤ (α : ℤ) * (H + 1) * l :=
    (le_mul_of_one_le_right (by positivity) (by omega)).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hl))
  linarith
theorem ZfL {H d s α a r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    ((((s : ℤ) * ((α : ℤ) - ZdY d a r)) : ℤ) : WithTop ℤ) ≤
      (moment H d s α a r hd hs hα - ZdX H d s α a r 0).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro z hz
  rw [moment, HahnSeries.coeff_sub, HahnSeries.SummableFamily.coeff_hsum]
  rw [finsum_eq_single _ 0]
  · exact sub_self _
  · intro l hl
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      (hz.trans_le (ZfK hd hs hα (Nat.pos_of_ne_zero hl)))
theorem ZfM {H d s α a r : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ((((s : ℤ) * ((α : ℤ) - ZdY d a r)) : ℤ) : WithTop ℤ) ≤
      (ZdX H d s α a r 0 - qInt s (-(r : ℤ) * a)).orderTop := by
  have hn : 1 - qInt s (α + 2 * a : ℕ) ≠ 0 := Zaz hs (by exact_mod_cast
    (show 0 < α + 2 * a by omega))
  push_cast at hn
  have hw : ZdM H d s α a 0 = 1 := by
    simp [ZdM, ZdL, Zcb, Zat, hn]
  rw [ZdX, hw, one_mul]
  simp only [Nat.mul_zero, Nat.add_zero, ZdF]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add, add_sub_cancel_right]
  apply ZaC
  intro b _
  rw [Zav, WithTop.coe_le_coe]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg s)
  have h₁ : (0 : ℤ) ≤ (α : ℤ) * b := by positivity
  have h₂ : (0 : ℤ) ≤ (2 * ((b : ℤ) + 1)) * a := by positivity
  have h₃ : (0 : ℤ) ≤ (d : ℤ) * ((r : ℤ) + 1)^2 := by positivity
  simp only [ZdY, Nat.cast_succ]
  linarith
theorem ZfN {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) (a r : ℕ) :
    Near (fun u => moment H d s (2 * u + 2) a r hd hs (by omega)) (qInt s (-(r : ℤ) * a)) := by
  apply ZfJ hs (ZdY d a r)
  intro u
  have hα : 0 < 2 * u + 2 := by omega
  rw [show moment H d s (2 * u + 2) a r hd hs hα - qInt s (-(r : ℤ) * a) =
    (moment H d s (2 * u + 2) a r hd hs (by omega) - ZdX H d s (2 * u + 2) a r 0) +
    (ZdX H d s (2 * u + 2) a r 0 - qInt s (-(r : ℤ) * a)) by ring]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    (le_min (ZfL (H := H) (a := a) (r := r) hd hs hα)
      (ZfM (H := H) (d := d) (a := a) (r := r) hs hα)).trans
      HahnSeries.min_orderTop_le_orderTop_add
theorem ZfO (s a step : ℕ) :
    ((↑(s * a : ℕ) : ℤ) : WithTop ℤ) ≤ (ZaG s a step - 1).orderTop := by
  have hf (n M : ℕ) (hn : n < s * a) :
      PowerSeries.coeff n (ZaE s a step M) = PowerSeries.coeff n 1 := by
    induction M with
    | zero => simp [ZaE]
    | succ M ih =>
      unfold ZaE at *
      rw [Finset.prod_range_succ, ZaH _ _, ih]
      exact hn.trans_le (Nat.mul_le_mul_left s (Nat.le_add_right _ _))
  rw [HahnSeries.le_orderTop_iff_forall]
  intro z hz
  rw [HahnSeries.coeff_sub, sub_eq_zero]
  by_cases hi : z < 0
  · have hh (p : PowerSeries ℚ) : (HahnSeries.ofPowerSeries ℤ ℚ p).coeff z = 0 := by
      rw [HahnSeries.ofPowerSeries_apply]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨n, hn⟩
      change (n : ℤ) = z at hn
      omega
    simpa only [ZaG, map_one] using (hh (ZaF s a step)).trans (hh 1).symm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    conv_rhs => rw [← (HahnSeries.ofPowerSeries ℤ ℚ).map_one]
    change (HahnSeries.ofPowerSeries ℤ ℚ (ZaF s a step)).coeff (n : ℤ) =
      (HahnSeries.ofPowerSeries ℤ ℚ 1).coeff (n : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
    rw [ZaF, ZaD, PowerSeries.coeff_mk]
    exact hf n (n + 1) (by exact_mod_cast (WithTop.coe_lt_coe.mp hz))
theorem ZfP {s : ℕ} (hs : 0 < s) (shift step : ℕ) :
    Near (fun u => ZaG s (2 * u + 2 + shift) step) 1 := by
  apply ZfJ hs 0
  intro a
  refine (WithTop.coe_le_coe.mpr ?_).trans (ZfO s _ _)
  push_cast
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
theorem ZfQ {s : ℕ} (hs : 0 < s) (a : ℕ) :
    Near (fun u => point s (2 * u + 2) a) (qInt s (-(a : ℤ))) := by
  apply ZfJ hs 0
  intro u
  rw [point, add_sub_cancel_left, Zav, WithTop.coe_le_coe]
  push_cast
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
def ZfR (s a : ℕ) : Zas := qInt s (-(a : ℤ))
theorem ZfS {d s : ℕ} (hs : 0 < s) :
    ZeJ (fun i : Fin d => ZfR s i.val) ≠ 0 := by
  unfold ZeJ
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hj' : i.val < j.val := (Finset.mem_filter.mp hj).2
  intro hf
  have he := congrArg HahnSeries.orderTop (sub_eq_zero.mp hf)
  simp only [ZfR, Zav, WithTop.coe_inj] at he
  have hn : (s : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  have := mul_left_cancel₀ hn he
  omega
theorem ZfT {d s : ℕ} (hs : 0 < s) :
    Near (fun a => ZeR d s (2 * a + 2))
      (ZeJ (fun i : Fin d => ZfR s i.val))⁻¹ := by
  unfold ZeR
  simp only [div_eq_mul_inv]
  rw [← one_mul ((ZeJ (fun i : Fin d => ZfR s i.val))⁻¹)]
  apply Zfz
  · unfold ZeP
    simpa only [Nat.add_assoc, Finset.prod_const_one] using ZfD (Finset.range (d + 1))
      (fun r a => (ZaG s (2 * a + 2 + (d + r)) 2)⁻¹) (fun _ => 1)
      (fun r _ => by simpa only [inv_one] using ZfB (ZfP hs (d + r) 2) one_ne_zero)
  · apply ZfB _ (ZfS hs)
    unfold ZeJ
    refine ZfD _ _ _ fun i _ => ZfD _ _ _ fun j _ => ?_
    simpa only [sub_eq_add_neg, ZfR] using Zfy (ZfQ hs j.val) (ZfI (ZfQ hs i.val))
def ZfU (H d s : ℕ) : Matrix (Fin d) (Fin (H + d)) Zas :=
  fun i j => (ZfR s i.val) ^ j.val
def ZfV (H d s : ℕ) (h : State H d) : Zas :=
  (ZeJ (fun i : Fin d => ZfR s i.val))⁻¹ * Zfi (ZfU H d s) h
theorem ZfW {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) (h : State H d) :
    Near (fun a => Zfl H d s (2 * a + 2) hd hs (by omega) h) (ZfV H d s h) := by
  unfold Zfl ZfV Zfi
  apply Zfz (ZfT hs)
  apply Zfz (Zfv _)
  apply ZfE
  intro a r
  let j := (Zbk (Zbe h) r).val
  have he : ZfR s a.val ^ j = qInt s (-(j : ℤ) * a.val) := by
    unfold ZfR
    rw [Zax]
    congr 1
    ring
  change Near (fun u => moment H d s (2 * u + 2) a.val j hd hs (by omega)) (ZfR s a.val ^ j)
  rw [he]
  exact ZfN hd hs a.val j
def ZfX (H d : ℕ) : State H d :=
  ⟨fun _ => ⟨H, Nat.lt_succ_self _⟩, fun _ _ _ => le_rfl⟩
theorem ZfY {H d : ℕ} (i : Fin H) : ZaY (ZfX H d) i = d := by
  simp [ZaY, ZfX, i.isLt]
theorem ZfZ {H d : ℕ} (i : Fin H) :
    ((Zbe (ZfX H d)).val i).val = d + i.val := by
  change ZaY (ZfX H d) i.rev + i.val = _
  rw [ZfY]
theorem Zga {H d s : ℕ} (g : State H d) :
    ZbS s (ZfX H d) g = if g = ZfX H d then (-1 : Zas) ^ (H * d) else 0 := by
  by_cases hg : g = ZfX H d
  · subst g
    rw [if_pos rfl, ZbS, Matrix.det_of_isLowerTriangular]
    · have hd (i : Fin H) : (phi s (ZfX H d)) i ((Zbe (ZfX H d)).val i) =
          (-1 : Zas) ^ d * qInt s (d.choose 2) := by
        rw [phi, ZfZ, ZfY, Polynomial.coeff_X_pow_mul, Zco]
      simp_rw [Matrix.submatrix_apply, id_eq, hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_pow, Zax, ← pow_mul, mul_left_comm, ← Zau, mul_comm d H]
      have he : -(H : ℤ) * d.choose 2 + (d.choose 2 : ℤ) * H = 0 := by ring
      rw [he, Zat, mul_one]
    · intro i j hij
      apply Zdt
      change ((Zbe (ZfX H d)).val i).val < ((Zbe (ZfX H d)).val j).val
      rw [ZfZ, ZfZ]
      exact Nat.add_lt_add_left (show i.val < j.val from hij) d
  · rw [if_neg hg]
    have hex : ∃ i : Fin H, parts g i < d := by
      by_contra! hh
      apply hg
      apply ZcR
      funext i
      change parts g i = ZaY (ZfX H d) i.rev
      rw [ZfY]
      exact le_antisymm (ZcL g i) (hh i)
    obtain ⟨i, hi⟩ := hex
    apply Zdv (i := i)
    change parts g i + i.val < ((Zbe (ZfX H d)).val i).val
    rw [ZfZ]
    omega
theorem Zgb {H d : ℕ} :
    Zbk (Zbe (ZfX H d)) =
      Fin.castLEOrderEmb (Nat.le_add_left d H) := by
  unfold Zbk
  symm
  apply Finset.orderEmbOfFin_unique'
  intro a
  rw [Zbj, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hh
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hh
  have he := congrArg Fin.val hb
  rw [ZfZ] at he
  change d + b.val = a.val at he
  have := a.isLt
  omega
theorem Zgc {H d s : ℕ} (hs : 0 < s) :
    ZfV H d s (ZfX H d) = (-1 : Zas) ^ (H * d) := by
  unfold ZfV Zfi Zfh
  rw [Zgb]
  have he : (ZfU H d s).submatrix id (Fin.castLEOrderEmb (Nat.le_add_left d H)) =
      Matrix.vandermonde (fun i : Fin d => ZfR s i.val) := rfl
  rw [he, Matrix.det_vandermonde]
  have hprod : (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (ZfR s j.val - ZfR s i.val)) =
      ZeJ (fun i : Fin d => ZfR s i.val) := by
    unfold ZeJ
    congr 1
    funext i
    rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext j; simp]
  rw [hprod, mul_left_comm, inv_mul_cancel₀ (ZfS hs), mul_one]
  simp [ZfY, Finset.sum_const, nsmul_eq_mul]
def Zgd (H d s : ℕ) (hd : 0 < d) (hs : 0 < s) (a : ℕ) : State H d → Zas :=
  ((ZbS s)⁻¹).mulVec (Zfl H d s (2 * a + 2) hd hs (by omega))
theorem Zge {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) (a : ℕ) :
    Zgd H d s hd hs a = (Zbo s (qInt s (2 * (a : ℤ) + 2))).mulVec
      (Zgd H d s hd hs (a + 1)) := by
  let B := ZbS (H := H) (d := d) s
  change B⁻¹.mulVec (Zfl H d s (2 * a + 2) hd hs (by omega)) =
    (Zbo s (qInt s (2 * (a : ℤ) + 2))).mulVec
      (B⁻¹.mulVec (Zfl H d s (2 * (a + 1) + 2) hd hs (by omega)))
  rw [Zfu hd hs (show 0 < 2 * a + 2 by omega), Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Zdz hs]
  have h : Zfl H d s (2 * a + 2 + 2) hd hs (by omega) =
      Zfl H d s (2 * (a + 1) + 2) hd hs (by omega) := by congr 1
  rw [h]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, B]
theorem Zgf {f : ℕ → Zas} {x : Zas} (h : Near f x) (n : ℕ) :
    Near (fun a => f a ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using Zfv 1
  | succ n ih => simpa only [pow_succ] using Zfz ih h
theorem Zgg {s : ℕ} (hs : 0 < s) :
    Near (fun a : ℕ => qInt s (2 * (a : ℤ) + 2)) 0 := by
  apply ZfJ hs 0
  intro a
  simp only [sub_zero, Zav, le_refl]
theorem Zgh {H d s : ℕ} (hs : 0 < s) (h g : State H d) :
    Near (fun a : ℕ => Zbo s (qInt s (2 * (a : ℤ) + 2)) h g) (Zbo s 0 h g) := by
  by_cases hv : Zbl h g
  · simp only [Zbo, if_pos hv]
    refine Zfz (Zfz (Zgf (Zgg hs) _) (Zfv _))
      (ZfC _ _ _ fun j _ => Zgf (Zgg hs) j)
  · simpa only [Zbo, if_neg hv] using Zfv 0
theorem Zgi {H d : ℕ} (s : ℕ) (h g : State H d) :
    Zbo s 0 h g = if g = Zbt h then 1 else 0 := by
  have hs : (∑ r ∈ Finset.range (Zbn h g + 1), (0 : Zas) ^ r) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      exact zero_pow hi
    · simp
  by_cases hv : Zbl h g
  · by_cases hsum : ∑ r, Zbm h g r = 0
    · have he := (Zbw h g).mp ⟨hv, hsum⟩
      rw [if_pos he]
      simp only [Zbo, if_pos hv, hsum, pow_zero, one_mul, hs, mul_one,
        Zbv hsum, Nat.cast_zero, mul_zero, Finset.sum_const_zero, Zat]
    · have hne : g ≠ Zbt h := fun he => hsum ((Zbw h g).mpr he).2
      simp [Zbo, hv, hne, zero_pow hsum]
  · have hne : g ≠ Zbt h := fun he => hv ((Zbw h g).mpr he).1
    simp [Zbo, hv, hne]
theorem Zgj {ι κ : Type*} [Fintype κ] {F : ℕ → Matrix ι κ Zas}
    {T : Matrix ι κ Zas} {v : ℕ → κ → Zas} {w : κ → Zas}
    (hF : ∀ i j, Near (fun a => F a i j) (T i j)) (hv : ∀ j, Near (fun a => v a j) (w j))
    (i : ι) : Near (fun a => (F a).mulVec (v a) i) (T.mulVec w i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact ZfC _ _ _ fun j _ => Zfz (hF i j) (hv j)
theorem Zgk {H d : ℕ} (s : ℕ) (v : State H d → Zas)
    (hv : v = (Zbo s 0).mulVec v) (h g : State H d) : v h = v g := by
  let z : State H d → State H d := Zbt
  have he (h' : State H d) : v h' = v (z h') := by
    have hh := congrFun hv h'
    simpa only [Matrix.mulVec, dotProduct, Zgi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, z] using hh
  have hz (k : ℕ) (h' : State H d) (i : ℕ) : ZaT (z^[k] h') i = ZaT h' (i + k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', show z = @Zbt H d from rfl,
        Zbu, ← show z = @Zbt H d from rfl, ih]; congr 1; omega
  have hi (k : ℕ) (h' : State H d) : v h' = v (z^[k] h') := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (he _)
  have hfin : z^[d] h = z^[d] g := by
    apply ZaS
    intro i
    rw [← ZaU (z^[d] h) i, ← ZaU (z^[d] g) i, hz, hz,
      ZaV _ (by omega), ZaV _ (by omega)]
  exact (hi d h).trans ((congrArg v hfin).trans (hi d g).symm)
theorem Zgl {H d s : ℕ} (hs : 0 < s) :
    ((ZbS s)⁻¹).mulVec (ZfV H d s) (ZfX H d) = 1 := by
  let B := ZbS (H := H) (d := d) s
  let v := B⁻¹.mulVec (ZfV H d s)
  have hB : IsUnit B.det := Zdy hs
  have he : B.mulVec v = ZfV H d s := by
    rw [show v = B⁻¹.mulVec (ZfV H d s) from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  have ht := congrFun he (ZfX H d)
  change ((B.mulVec v) (ZfX H d)) = _ at ht
  simp only [Matrix.mulVec, dotProduct, B, Zga, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Zgc hs] at ht
  have hn : (-1 : Zas) ^ (H * d) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ hn
  exact ht.trans (mul_one _).symm
set_option maxHeartbeats 800000 in
theorem Zgm {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) :
    ZbO (fun a => ((ZbS s)⁻¹).mulVec
      (Zfl H d s (2 * a + 2) hd hs (by omega))) := by
  let B := ZbS (H := H) (d := d) s
  let v := B⁻¹.mulVec (ZfV H d s)
  let u := Zgd H d s hd hs
  have hu (h : State H d) : Near (fun a => u a h) (v h) :=
    Zgj (F := fun _ => B⁻¹) (fun _ _ => Zfv _)
      (ZfW hd hs) h
  have hv : v = (Zbo s 0).mulVec v := by
    funext h
    apply ZfG (hu h)
    have hh := Zgj (F := fun a => Zbo s (qInt s (2 * (a : ℤ) + 2)))
      (Zgh hs) (v := fun a => u (a + 1)) (fun j => ZfF (hu j)) h
    change Near (fun a => (Zbo s (qInt s (2 * (a : ℤ) + 2))).mulVec
      (Zgd H d s hd hs (a + 1)) h) _ at hh
    simpa only [← Zge hd hs] using hh
  have hv₁ (h : State H d) : v h = 1 :=
    (Zgk s v hv h (ZfX H d)).trans (Zgl hs)
  change ZbO u
  intro N
  have he : ∀ᶠ a : ℕ in Filter.atTop, ∀ h : State H d,
      ((N + 1 : ℤ) : WithTop ℤ) ≤ (u a h - 1).orderTop :=
    Filter.eventually_all.mpr fun h => by simpa only [hv₁ h] using hu h (N + 1)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp he
  exact ⟨A, fun a ha h j hj => HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr (by omega : j < N + 1)).trans_le (hA a ha h))⟩
theorem Zgn {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) (a : ℕ) :
    (tail s a : State H d → Zas) = ((ZbS s)⁻¹).mulVec
      (Zfl H d s (2 * a + 2) hd hs (by omega)) := by
  exact funext fun h => (ZbQ hs (Zgd H d s hd hs)
    (fun j g => congrFun (Zge hd hs j) g) (Zgm hd hs) a h).symm
abbrev Zgo (d : ℕ) := Fin (d + 2) × Fin (d + 1)
def Zgp {d : ℕ} (c : Zgo d) : Zad d := (-(c.1.val : ℤ) - 1, c.2)
def Zgq {H d : ℕ} (boundary : Fin (d + 1) → ℕ)
    (f : Zgo d → Fin (H + 1)) (c : Zgo d) : ℕ :=
  let label := (cellOf (Zgp c)).2
  if 0 < label then (f c).val else if -1 ≤ label then boundary c.2 else 0
def Zgr (d : ℕ) : Finset (Finset (Zgo d)) :=
  (Finset.univ : Finset (Zgo d)).powerset.filter fun C =>
    ∀ a ∈ C, ∀ b ∈ C, within (Zgp a) (Zgp b) ∨
      within (Zgp b) (Zgp a)
def Zgs {H d : ℕ} (s : ℕ) (boundary : Fin (d + 1) → ℕ) (h : State H d) : Zas :=
  ∑ f : Zgo d → Fin (H + 1),
    if (∀ c, (cellOf (Zgp c)).2 ≤ 0 → (f c).val = 0) ∧
       (∀ C ∈ Zgr d, (∑ c ∈ C, Zgq boundary f c) ≤ H) ∧
       (∀ r : Fin d, ZaT h r.val =
         ((Zgr d).filter fun C => ∀ c ∈ C, (r.val : ℤ) ≤ Zag (Zgp c)).sup
           fun C => ∑ c ∈ C, Zgq boundary f c) then
      qInt s (∑ c, (cellOf (Zgp c)).2.toNat * (f c).val : ℕ)
    else 0
def Zgt {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ) (s : ℕ) :
    State (Zaa k) (rowGap kind n) → Zas := Zgs s (Zac kind k)
def Zgu (d : ℕ) (a : ℤ) : Finset (Zad d) :=
  Finset.univ.image (fun r : Fin (d + 1) => (a, r))
theorem Zgv {d : ℕ} (a : ℤ) (i : Zad d) : i ∈ Zgu d a ↔ i.1 = a := by
  constructor
  · rintro hi
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
    rfl
  · intro hi
    exact Finset.mem_image.mpr ⟨i.2, Finset.mem_univ _, Prod.ext hi.symm rfl⟩
def Zgw {d : ℕ} (S : Finset (Zad d)) (b : ℤ) : Finset (Finset (Zad d)) :=
  S.powerset.filter (fun C => nested C ∧ ∀ i ∈ C, b ≤ Zag i)
theorem Zgx {d : ℕ} (S : Finset (Zad d)) (b : ℤ) (C : Finset (Zad d)) :
    C ∈ Zgw S b ↔ C ⊆ S ∧ nested C ∧ ∀ i ∈ C, b ≤ Zag i := by
  simp only [Zgw, Finset.mem_filter, Finset.mem_powerset]
def Zgy {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (b : ℤ) : ℕ :=
  (Zgw S b).sup (fun C => ∑ i ∈ C, e i)
theorem Zgz {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (b : ℤ) :
    ∃ C ∈ Zgw S b, Zgy S e b = ∑ i ∈ C, e i := by
  refine Finset.exists_mem_eq_sup _ ⟨∅, ?_⟩ _
  rw [Zgx]
  simp [nested]
theorem ZgA {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (b : ℤ)
    (h : ∀ i ∈ S, Zag i < b) : Zgy S e b = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro C hC
  have hc := (Zgx S b C).mp hC
  have he : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
    (not_le_of_gt (h i (hc.1 hi))) (hc.2.2 i hi)
  simp [he]
theorem ZgB {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (hold : ∀ i ∈ S, i.1 < a) (r : Fin (d + 1)) :
    Zgy (S ∪ Zgu d a) e (a + r.val) =
      e (a, r) + max (Zgy S e (a + r.val)) (Zgy (S ∪ Zgu d a) e (a + r.val + 1)) := by
  let T := S ∪ Zgu d a
  let p : Zad d := (a, r)
  let b : ℤ := a + r.val
  have hp : p ∈ T := Finset.mem_union_right _ ((Zgv a p).mpr rfl)
  have hleft (q : Zad d) (hq : q ∈ T) : q.1 ≤ a := by
    rcases Finset.mem_union.mp hq with hq | hq
    · exact (hold q hq).le
    · rw [(Zgv a q).mp hq]
  change Zgy T e b = e p + max (Zgy S e b) (Zgy T e (b + 1))
  refine le_antisymm (Finset.sup_le fun C hc => ?_) ?_
  · obtain ⟨hsub, hn, hr⟩ := (Zgx T b C).mp hc
    let A := C.erase p
    have hAc : A ⊆ C := Finset.erase_subset p C
    have hstrength (q : Zad d) (hq : q ∈ A) (hqa : q.1 = a) : b + 1 ≤ Zag q := by
      have h := hr q (hAc hq)
      have hneq : q.2.val ≠ r.val := by
        intro he
        apply (Finset.mem_erase.mp hq).1
        exact Prod.ext hqa (Fin.ext he)
      change a + r.val ≤ q.1 + q.2.val at h
      change a + r.val + 1 ≤ q.1 + q.2.val
      omega
    have hsum : (∑ i ∈ C, e i) ≤ e p + ∑ i ∈ A, e i := by
      by_cases hpC : p ∈ C
      · have hh := Finset.sum_erase_add C e hpC
        change (∑ i ∈ A, e i) + e p = _ at hh
        omega
      · have he : A = C := Finset.erase_eq_of_notMem hpC
        rw [he]
        omega
    apply hsum.trans
    apply Nat.add_le_add_left
    by_cases he : ∃ q ∈ A, q.1 = a
    · obtain ⟨q, hq, hqa⟩ := he
      apply le_max_of_le_right
      apply Finset.le_sup (f := fun C => ∑ i ∈ C, e i)
      refine (Zgx T (b + 1) A).mpr ⟨hAc.trans hsub,
        fun i hi j hj => hn i (hAc hi) j (hAc hj), ?_⟩
      intro x hx
      by_cases hxa : x.1 = a
      · exact hstrength x hx hxa
      · rcases hn x (hAc hx) q (hAc hq) with h | h
        · exact False.elim (hxa ((hleft x (hsub (hAc hx))).antisymm (hqa ▸ h.1)))
        · exact (hstrength q hq hqa).trans h.2
    · apply le_max_of_le_left
      apply Finset.le_sup (f := fun C => ∑ i ∈ C, e i)
      refine (Zgx S b A).mpr ⟨?_, fun i hi j hj => hn i (hAc hi) j (hAc hj),
        fun i hi => hr i (hAc hi)⟩
      intro i hi
      rcases Finset.mem_union.mp (hsub (hAc hi)) with h | h
      · exact h
      · exact (he ⟨i, hi, (Zgv a i).mp h⟩).elim
  · have insert_bound (C : Finset (Zad d)) (hC : C ∈ Zgw T b) (hpC : p ∉ C) :
        e p + ∑ i ∈ C, e i ≤ Zgy T e b := by
      obtain ⟨hsub, hn, hr⟩ := (Zgx T b C).mp hC
      have hwithin (q : Zad d) (hq : q ∈ C) : within p q := ⟨hleft q (hsub hq), hr q hq⟩
      have hmem : insert p C ∈ Zgw T b := by
        apply (Zgx T b _).mpr
        refine ⟨Finset.insert_subset_iff.mpr ⟨hp, hsub⟩, ?_, ?_⟩
        · intro i hi j hj
          rw [Finset.mem_insert] at hi hj
          rcases hi with rfl | hi <;> rcases hj with rfl | hj
          · exact Or.inl ⟨le_rfl, le_rfl⟩
          · exact Or.inl (hwithin j hj)
          · exact Or.inr (hwithin i hi)
          · exact hn i hi j hj
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact le_rfl
          · exact hr i hi
      simpa only [Finset.sum_insert hpC, Zgy] using
        (Finset.le_sup (f := fun C => ∑ i ∈ C, e i) hmem : (∑ i ∈ insert p C, e i) ≤ Zgy T e b)
    rw [← max_add_add_left]
    apply max_le
    · obtain ⟨C, hC, hc⟩ := Zgz S e b
      obtain ⟨hsub, hn, hr⟩ := (Zgx S b C).mp hC
      rw [hc]
      exact insert_bound C ((Zgx T b C).mpr
        ⟨hsub.trans Finset.subset_union_left, hn, hr⟩) (fun h => (lt_irrefl a) (hold p (hsub h)))
    · obtain ⟨C, hC, hc⟩ := Zgz T e (b + 1)
      obtain ⟨hsub, hn, hr⟩ := (Zgx T (b + 1) C).mp hC
      rw [hc]
      exact insert_bound C ((Zgx T b C).mpr
        ⟨hsub, hn, fun i hi => (le_add_of_nonneg_right (by decide : (0 : ℤ) ≤ 1)).trans (hr i hi)⟩)
        (fun h => by have hh := hr p h; change b + 1 ≤ b at hh; omega)
def ZgC {d : ℕ} (e : Zad d → ℕ) (a : ℤ) (r : ℕ) : ℕ :=
  if h : r ≤ d then e (a, ⟨r, Nat.lt_succ_of_le h⟩) else 0
theorem ZgD {H d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (hold : ∀ i ∈ S, i.1 < a) (h : State H d)
    (hh : ∀ r : Fin d, ZaT h r.val = Zgy S e (a + r.val))
    (r : ℕ) (hr : r ≤ d + 1) :
    Zgy (S ∪ Zgu d a) e (a + r) = Zbp h (ZgC e a) r := by
  have hprev (j : ℕ) : ZaT h j = Zgy S e (a + j) := by
    by_cases hj : j < d
    · exact hh ⟨j, hj⟩
    · rw [ZaV h (Nat.le_of_not_gt hj)]
      symm
      apply ZgA
      intro i hi
      have hi' := hold i hi
      have hlen := i.2.isLt
      change i.1 + i.2.val < a + j
      omega
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [Zbq]
    apply ZgA
    intro i hi
    have hlen := i.2.isLt
    have hle : i.1 ≤ a := by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (hold i hi).le
      · exact ((Zgv a i).mp hi).le
    change i.1 + i.2.val < a + (d + 1 : ℕ)
    omega
  | of_succ r hr ih =>
    have hrd : r ≤ d := Nat.le_of_lt_succ hr
    have he := ZgB S e a hold (⟨r, hr⟩ : Fin (d + 1))
    change Zgy (S ∪ Zgu d a) e (a + r) =
        e (a, ⟨r, hr⟩) + max (Zgy S e (a + r)) (Zgy (S ∪ Zgu d a) e (a + r + 1)) at he
    rw [he, Zbr h (ZgC e a) hrd, hprev r, ZgC, dif_pos hrd]
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc] at ih
    rw [ih]
def ZgE {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (H : ℕ) : Prop :=
  ∀ C ⊆ S, nested C → (∑ i ∈ C, e i) ≤ H
theorem ZgF {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (h : ZgE S e H) (b : ℤ) : Zgy S e b ≤ H := by
  apply Finset.sup_le
  intro C hC
  obtain ⟨hsub, hn, _⟩ := (Zgx S b C).mp hC
  exact h C hsub hn
theorem ZgG {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (a : ℤ) (hold : ∀ i ∈ S, i.1 < a) (hb : ZgE S e H) :
    ZgE (S ∪ Zgu d a) e H ↔ Zgy (S ∪ Zgu d a) e a ≤ H := by
  constructor
  · intro h
    exact ZgF h a
  · intro h C hsub hn
    by_cases hex : ∃ i ∈ C, i.1 = a
    · obtain ⟨i, hi, ha⟩ := hex
      have hright (j : Zad d) (hj : j ∈ C) : a ≤ Zag j := by
        rcases Finset.mem_union.mp (hsub hj) with hj' | hj'
        · have hi' : a ≤ Zag i := by unfold Zag; rw [ha]; omega
          rcases hn i hi j hj with h | h
          · exact hi'.trans h.2
          · exact False.elim ((not_le_of_gt (hold j hj')) (ha ▸ h.1))
        · unfold Zag
          rw [(Zgv a j).mp hj']
          omega
      have hm := (Zgx (S ∪ Zgu d a) a C).mpr ⟨hsub, hn, hright⟩
      exact (Finset.le_sup (f := fun C => ∑ i ∈ C, e i) hm).trans h
    · apply hb C _ hn
      intro i hi
      rcases Finset.mem_union.mp (hsub hi) with hh | hh
      · exact hh
      · exact (hex ⟨i, hi, (Zgv a i).mp hh⟩).elim
theorem ZgH {H d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (hold : ∀ i ∈ S, i.1 < a) (hb : ZgE S e H) (h g : State H d)
    (hh : ∀ r : Fin d, ZaT h r.val = Zgy S e (a + r.val)) :
    (Zbl h g ∧ (∀ r : Fin d, ZgC e a (r.val + 1) = Zbm h g r) ∧
      ZgC e a 0 ≤ Zbn h g) ↔
    ZgE (S ∪ Zgu d a) e H ∧
      ∀ r : Fin d, ZaT g r.val = Zgy (S ∪ Zgu d a) e (a + r.val + 1) := by
  rw [Zbs h g _ (fun r hr => dif_neg (not_le_of_gt hr)), ZgG a hold hb]
  have hzero := ZgD S e a hold h hh 0 (Nat.zero_le _)
  rw [Nat.cast_zero, add_zero] at hzero
  rw [hzero]
  have hstep (r : Fin d) : Zgy (S ∪ Zgu d a) e (a + r.val + 1) =
      Zbp h (ZgC e a) (r.val + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      ZgD S e a hold h hh (r.val + 1) (Nat.succ_le_succ r.isLt.le)
  simp_rw [hstep]
  unfold Zbp
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_Icc, Nat.zero_le, true_and, Nat.range_succ_eq_Icc_zero]
abbrev Column (H d : ℕ) := Fin (d + 1) → Fin (H + 1)
def ZgI {H K d : ℕ} (h g : State H d) (f : Column K d) : Prop :=
  Zbl h g ∧ (∀ r : Fin d, (f r.succ).val = Zbm h g r) ∧ (f 0).val ≤ Zbn h g
def ZgJ {H d : ℕ} (a : ℕ) (f : Column H d) : ℕ :=
  ∑ r : Fin (d + 1), (2 * a + 2 + r.val) * (f r).val
theorem ZgK {H K d : ℕ} (h g g' : State H d) (f : Column K d)
    (h₁ : ZgI h g f) (h₂ : ZgI h g' f) : g = g' := by
  let z (r : ℕ) := if hr : r ≤ d then (f ⟨r, Nat.lt_succ_of_le hr⟩).val else 0
  have hz (r : ℕ) (hr : d < r) : z r = 0 := dif_neg (not_le_of_gt hr)
  have hg (g : State H d) (hleg : ZgI h g f) :=
    have hp (i : Fin d) : z (i.val + 1) = Zbm h g i :=
      (show z (i.val + 1) = (f i.succ).val from dif_pos i.isLt).trans (hleg.2.1 i)
    have h0 : z 0 ≤ Zbn h g := by
      dsimp only [z]
      rw [dif_pos (Nat.zero_le d)]
      rw [show (⟨0, Nat.lt_succ_of_le (Nat.zero_le d)⟩ : Fin (d + 1)) = 0 by exact Fin.ext rfl]
      exact hleg.2.2
    ((Zbs h g z hz).mp ⟨hleg.1, hp, h0⟩).2
  apply ZaS
  intro i
  rw [← ZaU, ← ZaU, hg g h₁ i, hg g' h₂ i]
def ZgL {K d : ℕ} (a : ℤ) (f : Column K d) : ℤ :=
  ∑ r : Fin (d + 1), (2 * a + 2 + r.val) * (f r).val
theorem ZgM {H K d s : ℕ} (hK : H ≤ K) (a : ℤ) (h g : State H d) :
    Zbo s (qInt s (2 * a + 2)) h g =
      ∑ f : Column K d, if ZgI h g f then qInt s (ZgL a f) else 0 := by
  rw [Zbz, ← Finset.sum_filter]
  by_cases hv : Zbl h g
  · rw [if_pos hv]
    let F (z : ℕ) (hz : z ∈ Finset.range (Zbn h g + 1)) : Column K d :=
      Fin.cases ⟨z, by
        have h₁ := Finset.mem_range.mp hz
        have h₂ : Zbn h g ≤ H := Nat.sub_le ..
        omega⟩ (fun i => ⟨Zbm h g i, by
          have h₁ := ZaW g i.val
          simp only [Zbm]
          omega⟩)
    refine Finset.sum_bij F ?_ ?_ ?_ ?_
    · intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, fun r => rfl, ?_⟩
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hz)
    · intro z hz z' hz' he
      exact congrArg (fun f : Column K d => (f 0).val) he
    · intro f hf
      have hh := (Finset.mem_filter.mp hf).2
      refine ⟨(f 0).val, Finset.mem_range.mpr (Nat.lt_succ_of_le hh.2.2), ?_⟩
      funext r
      induction r using Fin.cases with
      | zero => apply Fin.ext; rfl
      | succ r => exact Fin.ext (hh.2.1 r).symm
    · intro z hz
      congr 1
      rw [ZgL, Fin.sum_univ_succ]
      simp only [F, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ,
        Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_zero, add_zero]
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      ring
  · rw [if_neg hv]
    symm
    apply Finset.sum_eq_zero
    intro f hf
    exact (hv ((Finset.mem_filter.mp hf).2.1)).elim
theorem ZgN {H d s : ℕ} (a : ℤ) (h g : State H d) :
    Zbo s (qInt s (2 * a + 2)) h g =
      ∑ f : Column H d, if ZgI h g f then qInt s (ZgL a f) else 0 :=
  ZgM le_rfl a h g
theorem ZgO {H d s : ℕ} (a : ℕ) (h g : State H d) :
    Zbo s (qInt s (2 * (a : ℤ) + 2)) h g =
      ∑ f : Column H d, if ZgI h g f then qInt s (ZgJ a f) else 0 := by
  rw [ZgN]
  simp only [ZgL, ZgJ, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
theorem ZgP {H K d : ℕ} {h g : State H d} {f : Column K d} (l : ℕ)
    (hh : ∀ r < l, ZaT h r = H) (hv : ZgI h g f) (r : Fin (d + 1))
    (hr : r.val < l) : (f r).val = 0 := by
  induction r using Fin.cases with
  | zero =>
    have h0 : ZaT h 0 = H := hh 0 hr
    have hh' := hv.2.2
    rw [Zbn, h0, max_eq_left (ZaW g 0), Nat.sub_self] at hh'
    exact Nat.le_zero.mp hh'
  | succ i =>
    rw [hv.2.1 i, Zbm, hh (i.val + 1) (by simpa only [Fin.val_succ] using hr),
      max_eq_left (ZaW g _)]
    exact Nat.sub_eq_zero_of_le (ZaW g _)
theorem ZgQ {d : ℕ} (S : Finset (Zad d)) (e f : Zad d → ℕ)
    (h : ∀ i ∈ S, e i = f i) (b : ℤ) : Zgy S e b = Zgy S f b := by
  unfold Zgy
  apply Finset.sup_congr rfl
  intro C hC
  exact Finset.sum_congr rfl fun i hi => h i (((Zgx S b C).mp hC).1 hi)
theorem ZgR {d H : ℕ} (S : Finset (Zad d)) (e f : Zad d → ℕ)
    (h : ∀ i ∈ S, e i = f i) : ZgE S e H ↔ ZgE S f H := by
  constructor <;> intro hb C hC hn
  · rw [← Finset.sum_congr (f := e) rfl (fun i hi => h i (hC hi))]
    exact hb C hC hn
  · rw [Finset.sum_congr (g := f) rfl (fun i hi => h i (hC hi))]
    exact hb C hC hn
theorem ZgS {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) :
    Antitone (Zgy S e) := by
  intro a b hab
  apply Finset.sup_le
  intro C hC
  have hh := (Zgx S b C).mp hC
  exact Finset.le_sup (f := fun C => ∑ i ∈ C, e i)
    ((Zgx S a C).mpr ⟨hh.1, hh.2.1, fun i hi => hab.trans (hh.2.2 i hi)⟩)
theorem ZgT {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ)
    (p : Zad d) (hp : p ∉ S)
    (hc : ∀ i ∈ S, e i ≠ 0 → within p i) (b : ℤ) :
    Zgy (insert p S) e b = Zgy S e b + if b ≤ Zag p then e p else 0 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro C hC
    obtain ⟨hs, hn, hr⟩ := (Zgx (insert p S) b C).mp hC
    by_cases h : p ∈ C
    · have hd : C.erase p ∈ Zgw S b := by
        refine (Zgx S b _).mpr ⟨?_, ?_, ?_⟩
        · intro i hi
          have hg := Finset.mem_erase.mp hi
          exact (Finset.mem_insert.mp (hs hg.2)).resolve_left hg.1
        · exact fun i hi j hj => hn i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
        · exact fun i hi => hr i (Finset.mem_of_mem_erase hi)
      rw [if_pos (hr p h), ← Finset.sum_erase_add C e h]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun D => ∑ i ∈ D, e i) hd) _
    · have hs' : C ⊆ S := fun i hi => (Finset.mem_insert.mp (hs hi)).resolve_left (fun hg => h (hg ▸ hi))
      exact (Finset.le_sup (f := fun D => ∑ i ∈ D, e i) ((Zgx S b C).mpr
        ⟨hs', hn, hr⟩)).trans (Nat.le_add_right _ _)
  · obtain ⟨C, hC, hsum⟩ := Zgz S e b
    obtain ⟨hs, hn, hr⟩ := (Zgx S b C).mp hC
    rw [hsum]
    by_cases h : b ≤ Zag p
    · let D := C.filter fun i => e i ≠ 0
      have hd : D ⊆ C := Finset.filter_subset _ _
      have he (i : Zad d) (hi : i ∈ D) : within p i :=
        hc i (hs (hd hi)) (Finset.mem_filter.mp hi).2
      have hmem : insert p D ∈ Zgw (insert p S) b := by
        refine (Zgx _ b _).mpr ⟨Finset.insert_subset_insert p (hd.trans hs), ?_, ?_⟩
        · intro i hi j hj
          rcases Finset.mem_insert.mp hi with hip | hiD <;> rcases Finset.mem_insert.mp hj with hjp | hjD
          · subst i; subst j; exact Or.inl ⟨le_rfl, le_rfl⟩
          · subst i; exact Or.inl (he _ hjD)
          · subst j; exact Or.inr (he _ hiD)
          · exact hn _ (hd hiD) _ (hd hjD)
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact h
          · exact hr _ (hd hi)
      have hd' : (∑ i ∈ D, e i) = ∑ i ∈ C, e i := by
        dsimp only [D]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hh : e i = 0 <;> simp [hh]
      have hh := Finset.le_sup (f := fun D => ∑ i ∈ D, e i) hmem
      rw [Finset.sum_insert (fun hm => hp (hs (hd hm))), hd', add_comm] at hh
      exact (if_pos h).symm ▸ hh
    · rw [if_neg h, add_zero]
      exact Finset.le_sup (f := fun D => ∑ i ∈ D, e i)
        ((Zgx _ b C).mpr ⟨hs.trans (Finset.subset_insert p S), hn, hr⟩)
theorem ZgU {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (he : ∀ b : ℤ, Zgy S e b ≤ H) : ZgE S e H := by
  intro C hs hn
  by_cases h : C.Nonempty
  · let D := C.image Zag
    have hd : D.Nonempty := h.image _
    let b := D.min' hd
    exact (Finset.le_sup (f := fun D => ∑ i ∈ D, e i)
      ((Zgx S b C).mpr ⟨hs, hn,
        fun i hi => Finset.min'_le D _ (Finset.mem_image_of_mem _ hi)⟩)).trans (he _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
theorem ZgV {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (p : Zad d) (hp : p ∉ S) (hc : ∀ i ∈ S, e i ≠ 0 → within p i) :
    ZgE (insert p S) e (H + e p) ↔ ZgE S e H := by
  constructor
  · intro hb
    apply ZgU
    intro b
    let b' := min b (Zag p)
    have hh := ZgF hb b'
    rw [ZgT S e p hp hc, if_pos (min_le_right _ _)] at hh
    exact (ZgS S e (min_le_left _ _)).trans (Nat.le_of_add_le_add_right hh)
  · intro hb
    apply ZgU
    intro b
    rw [ZgT S e p hp hc]
    exact Nat.add_le_add (ZgF hb b) (by split_ifs <;> omega)
def ZgW {d H : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (h : ZgE S e H) : State H d :=
  ⟨fun r => ⟨Zgy S e (a + r.val), Nat.lt_succ_of_le (ZgF h _)⟩,
    fun i j hij => ZgS S e (show a + (i.val : ℤ) ≤ a + j.val from by
      have hle : i.val ≤ j.val := hij
      omega)⟩
theorem ZgX {d H : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (h : ZgE S e H) (i : Fin d) :
    ZaT (ZgW S e a h) i.val = Zgy S e (a + i.val) := by
  rw [ZaU]
  rfl
def ZgY {d H : ℕ} (a : ℤ) (e : Zad d → ℕ) (f : Column H d) (i : Zad d) : ℕ :=
  if i.1 = a then (f i.2).val else e i
def ZgZ (d : ℕ) (a : ℕ) : ℕ → Finset (Zad d) → Finset (Zad d)
  | 0, S => S
  | n + 1, S => ZgZ d (a + 1) n (S ∪ Zgu d a)
def Zha {d H : ℕ} (a : ℕ) : (n : ℕ) → (Zad d → ℕ) → (Fin n → Column H d) →
    Zad d → ℕ
  | 0, e, _ => e
  | n + 1, e, f => Zha (a + 1) n (ZgY a e (f 0)) (fun j => f j.succ)
theorem Zhb {d : ℕ} (a l : ℕ) (S : Finset (Zad d)) :
    S ⊆ ZgZ d a l S := by
  induction l generalizing a S with
  | zero => exact fun _ h => h
  | succ l ih => exact Finset.subset_union_left.trans (ih (a + 1) _)
theorem Zhc {d H : ℕ} (a l : ℕ) (e : Zad d → ℕ) (f : Fin l → Column H d)
    (i : Zad d) (hi : i.1 < a) : Zha a l e f i = e i := by
  induction l generalizing a e with
  | zero => rfl
  | succ l ih =>
    rw [Zha, ih (a + 1) (ZgY a e (f 0)) (fun j => f j.succ)
      (lt_of_lt_of_le hi (by exact_mod_cast Nat.le_succ a))]
    simp [ZgY, ne_of_lt hi]
def Zhd {d H : ℕ} (a l : ℕ) (f : Fin l → Column H d) : ℕ :=
  ∑ j : Fin l, ZgJ (a + j.val) (f j)
theorem Zhe {d H l : ℕ} (a : ℕ) (g : Column H d) (f : Fin l → Column H d) :
    Zhd a (l + 1) (Fin.cons g f) = ZgJ a g + Zhd (a + 1) l f := by
  unfold Zhd
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, add_zero, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by congr 1; omega
theorem Zhf {d H K : ℕ} (a : ℤ) (S : Finset (Zad d)) (e : Zad d → ℕ)
    (hb : ZgE S e H) (hold : ∀ i ∈ S, i.1 < a) (h g : State H d)
    (hh : ∀ r : Fin d, ZaT h r.val = Zgy S e (a + r.val)) (f : Column K d) :
    ZgI h g f ↔ ZgE (S ∪ Zgu d a) (ZgY a e f) H ∧
      ∀ r : Fin d, ZaT g r.val = Zgy (S ∪ Zgu d a) (ZgY a e f) (a + r.val + 1) := by
  have he (i : Zad d) (hi : i ∈ S) : e i = ZgY a e f i := by
    simp [ZgY, ne_of_lt (hold i hi)]
  have hbb := (ZgR S _ _ he).mp hb
  have hhh (r : Fin d) : ZaT h r.val = Zgy S (ZgY a e f) (a + r.val) :=
    (hh r).trans (ZgQ S _ _ he _)
  have hc (r : Fin (d + 1)) : ZgC (ZgY a e f) a r.val = (f r).val := by
    simp [ZgC, ZgY, Nat.le_of_lt_succ r.isLt]
  have hr (r : Fin d) : ZgC (ZgY a e f) a (r.val + 1) = (f r.succ).val := hc r.succ
  have h0 : ZgC (ZgY a e f) a 0 = (f 0).val := by
    simpa only [Fin.val_zero] using hc (0 : Fin (d + 1))
  simpa only [ZgI, hr, h0] using
    ZgH S (ZgY a e f) a hold hbb h g hhh
theorem Zhg {H d : ℕ} (s a l : ℕ) (S : Finset (Zad d)) (e : Zad d → ℕ)
    (hold : ∀ i ∈ S, i.1 < a) (hb : ZgE S e H) (h : State H d)
    (hh : ∀ r : Fin d, ZaT h r.val = Zgy S e ((a : ℤ) + r.val)) :
    ZbG s a l h =
      ∑ f : Fin l → Column H d, if ZgE (ZgZ d a l S) (Zha a l e f) H
        then qInt s (Zhd a l f) else 0 := by
  induction l generalizing a S e h with
  | zero =>
    rw [Fintype.sum_unique]
    simp [ZbG, ZgZ, Zha, Zhd, hb, Zat]
  | succ l ih =>
    rw [ZbG]
    simp_rw [ZgO, Finset.sum_mul]
    rw [Finset.sum_comm]
    let W (f : Fin (l + 1) → Column H d) :=
      if ZgE (ZgZ d a (l + 1) S) (Zha a (l + 1) e f) H then
        qInt s (Zhd a (l + 1) f) else 0
    have he : (∑ f : Fin (l + 1) → Column H d, W f) =
        ∑ z : Column H d, ∑ f : Fin l → Column H d, W (Fin.cons z f) := by
      calc
        _ = ∑ p : Column H d × (Fin l → Column H d), W (Fin.cons p.1 p.2) :=
          (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (l + 1) => Column H d)) _ W (fun _ => rfl)).symm
        _ = _ := Fintype.sum_prod_type (fun p : Column H d × (Fin l → Column H d) => W (Fin.cons p.1 p.2))
    change _ = ∑ f, W f
    rw [he]
    apply Finset.sum_congr rfl
    intro z _
    let S' := S ∪ Zgu d a
    let e' := ZgY a e z
    have hleft (i : Zad d) (hi : i ∈ S') : i.1 < (a + 1 : ℕ) := by
      rcases Finset.mem_union.mp hi with hi | hi
      · have h := hold i hi
        push_cast
        omega
      · have h := (Zgv a i).mp hi
        push_cast
        omega
    have hleg (g : State H d) := Zhf (a : ℤ) S e hb hold h g hh z
    by_cases hb' : ZgE S' e' H
    · let g := ZgW S' e' ((a + 1 : ℕ) : ℤ) hb'
      have hg' (r : Fin d) : ZaT g r.val = Zgy S' e' ((a + 1 : ℕ) + (r.val : ℤ)) :=
        ZgX _ _ _ _ _
      have hg : ZgI h g z := (hleg g).mpr ⟨hb', fun r => by
        simpa only [Nat.cast_add, Nat.cast_one, add_right_comm] using hg' r⟩
      rw [Finset.sum_eq_single g]
      · rw [if_pos hg, ih (a + 1) S' e' hleft hb' g hg']
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        simp only [W, ZgZ, Zha, Fin.cons_zero, Fin.cons_succ, Zhe,
          Nat.cast_add, Zau, S', e']
        split_ifs <;> simp
      · intro g' _ hne
        have hn : ¬ ZgI h g' z := fun hg' => hne (ZgK h g' g z hg' hg)
        simp [hn]
      · simp
    · have hl : (∑ g : State H d, (if ZgI h g z then qInt s (ZgJ a z) else 0) *
        ZbG s (a + 1) l g) = 0 := by
        apply Finset.sum_eq_zero
        intro g _
        have hn : ¬ ZgI h g z := fun hg => hb' ((hleg g).mp hg).1
        simp [hn]
      rw [hl]
      symm
      apply Finset.sum_eq_zero
      intro f _
      have hn : ¬ ZgE (ZgZ d (a + 1) l S') (Zha (a + 1) l e' f) H := by
        intro hbad
        apply hb'
        apply (ZgR S' e' (Zha (a + 1) l e' f)
          (fun i hi => (Zhc (a + 1) l e' f i (hleft i hi)).symm)).mpr
        exact fun C hC hn => hbad C (hC.trans (Zhb (a + 1) l S')) hn
      simpa only [W, ZgZ, Zha, Fin.cons_zero, Fin.cons_succ, S', e', if_neg hn]
theorem Zhh {d : ℕ} (a l : ℕ) (S : Finset (Zad d)) (i : Zad d) :
    i ∈ ZgZ d a l S ↔ i ∈ S ∨ (a : ℤ) ≤ i.1 ∧ i.1 < (a : ℤ) + l := by
  induction l generalizing a S with
  | zero => simp [ZgZ]
  | succ l ih =>
    have h : (i.1 = (a : ℤ) ∨ ((a + 1 : ℕ) : ℤ) ≤ i.1 ∧ i.1 < ((a + 1 : ℕ) : ℤ) + l) ↔
        (a : ℤ) ≤ i.1 ∧ i.1 < (a : ℤ) + (l + 1 : ℕ) := by
      push_cast
      omega
    rw [ZgZ, ih, Finset.mem_union, Zgv, or_assoc, h]
theorem Zhi {d H : ℕ} (a l : ℕ) (e : Zad d → ℕ) (f : Fin l → Column H d)
    (i : Zad d) (ha : (a : ℤ) ≤ i.1) (hl : i.1 < (a : ℤ) + l) :
    Zha a l e f i = (f ⟨(i.1 - a).toNat, by omega⟩ i.2).val := by
  induction l generalizing a e with
  | zero => omega
  | succ l ih =>
    by_cases he : i.1 = a
    · have hn : i.1 < (a + 1 : ℕ) := by push_cast; omega
      rw [Zha, Zhc (a + 1) l (ZgY a e (f 0)) (fun j => f j.succ) i hn]
      have he' : (⟨(i.1 - a).toNat, by omega⟩ : Fin (l + 1)) = 0 := Fin.ext (by dsimp; omega)
      simp [ZgY, he, he']
    · have h₁ : ((a + 1 : ℕ) : ℤ) ≤ i.1 := by push_cast; omega
      have h₂ : i.1 < ((a + 1 : ℕ) : ℤ) + l := by push_cast; omega
      have hs := ih (a + 1) (ZgY a e (f 0)) (fun j => f j.succ) h₁ h₂
      rw [Zha, hs]
      congr 3
      apply Fin.ext
      change (i.1 - ((a + 1 : ℕ) : ℤ)).toNat + 1 = (i.1 - (a : ℤ)).toNat
      push_cast at *
      omega
def Zhj (d : ℕ) : Zgo d ↪ Zad d where
  toFun := Zgp
  inj' := by
    intro p q he
    apply Prod.ext
    · apply Fin.ext
      have h := congrArg Prod.fst he
      change -(p.1.val : ℤ) - 1 = -(q.1.val : ℤ) - 1 at h
      omega
    · exact congrArg (fun i : Zad d => i.2) he
def Zhk (d : ℕ) : Finset (Zad d) :=
  Finset.univ.map (Zhj d)
theorem Zhl {d : ℕ} (i : Zad d) :
    i ∈ Zhk d ↔ -((d + 2 : ℕ) : ℤ) ≤ i.1 ∧ i.1 < 0 := by
  constructor
  · intro hi
    obtain ⟨c, _, hc⟩ := Finset.mem_map.mp hi
    rw [← hc]
    change -((d + 2 : ℕ) : ℤ) ≤ -(c.1.val : ℤ) - 1 ∧ -(c.1.val : ℤ) - 1 < 0
    have := c.1.isLt
    omega
  · rintro ⟨h₁, h₂⟩
    let c : Zgo d := (⟨(-i.1 - 1).toNat, by omega⟩, i.2)
    refine Finset.mem_map.mpr ⟨c, Finset.mem_univ _, Prod.ext ?_ rfl⟩
    change -((((-i.1 - 1).toNat) : ℕ) : ℤ) - 1 = i.1
    omega
def Zhm {H d : ℕ} (boundary : Fin (d + 1) → ℕ)
    (f : Zgo d → Fin (H + 1)) (i : Zad d) : ℕ :=
  if hi : (-i.1 - 1).toNat < d + 2 then Zgq boundary f (⟨(-i.1 - 1).toNat, hi⟩, i.2) else 0
theorem Zhn {H d : ℕ} (boundary : Fin (d + 1) → ℕ) (f : Zgo d → Fin (H + 1))
    (c : Zgo d) : Zhm boundary f (Zhj d c) = Zgq boundary f c := by
  have h : (-(Zhj d c).1 - 1).toNat = c.1.val := by
    change (- (-(c.1.val : ℤ) - 1) - 1).toNat = c.1.val
    omega
  have hc : (-(Zhj d c).1 - 1).toNat < d + 2 := h ▸ c.1.isLt
  rw [Zhm, dif_pos hc]
  congr 1
  apply Prod.ext
  · exact Fin.ext h
  · rfl
theorem Zho {d : ℕ} (C : Finset (Zgo d)) :
    C ∈ Zgr d ↔ nested (C.map (Zhj d)) := by
  simp only [Zgr, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  constructor
  · intro h i hi j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hj
    exact h p hp q hq
  · intro h p hp q hq
    exact h _ (Finset.mem_map_of_mem (Zhj d) hp) _ (Finset.mem_map_of_mem (Zhj d) hq)
theorem Zhp {d : ℕ} {C : Finset (Zad d)} (hC : C ⊆ Zhk d) :
    (C.preimage (Zhj d) (Zhj d).injective.injOn).map (Zhj d) = C := by
  ext i
  rw [Finset.mem_map]
  exact ⟨fun ⟨c, hc, he⟩ => he ▸ Finset.mem_preimage.mp hc, fun hi => by
    obtain ⟨c, _, hc⟩ := Finset.mem_map.mp (hC hi)
    exact ⟨c, Finset.mem_preimage.mpr (hc.symm ▸ hi), hc⟩⟩
theorem Zhq {H d : ℕ} (boundary : Fin (d + 1) → ℕ)
    (f : Zgo d → Fin (H + 1)) :
    ZgE (Zhk d) (Zhm boundary f) H ↔
      ∀ C ∈ Zgr d, (∑ i ∈ C, Zgq boundary f i) ≤ H := by
  constructor
  · intro h C hC
    have hn := (Zho C).mp hC
    have hh := h (C.map (Zhj d)) (Finset.map_subset_map.mpr (Finset.subset_univ C)) hn
    simpa only [Finset.sum_map, Zhn] using hh
  · intro h C hC hn
    let D := C.preimage (Zhj d) (Zhj d).injective.injOn
    have hD : D.map (Zhj d) = C := Zhp hC
    rw [← hD, Finset.sum_map]
    simp_rw [Zhn]
    exact h D ((Zho D).mpr (hD ▸ hn))
theorem Zhr {H d : ℕ} (boundary : Fin (d + 1) → ℕ)
    (f : Zgo d → Fin (H + 1)) (b : ℤ) :
    Zgy (Zhk d) (Zhm boundary f) b =
      ((Zgr d).filter fun C => ∀ i ∈ C, b ≤ Zag (Zgp i)).sup
        (fun C => ∑ i ∈ C, Zgq boundary f i) := by
  let B := (Zgr d).filter fun C => ∀ i ∈ C, b ≤ Zag (Zgp i)
  let e := Zhm boundary f
  change Zgy (Zhk d) e b = B.sup _
  have hm (D : Finset (Zgo d)) :
      D ∈ B ↔ D.map (Zhj d) ∈ Zgw (Zhk d) b := by
    rw [Zgx, Zhk, Finset.map_subset_map]
    simp only [B, Finset.mem_filter, Zho, Finset.subset_univ, true_and, Finset.forall_mem_map]
    rfl
  refine le_antisymm (Finset.sup_le fun C hC => ?_) (Finset.sup_le fun C hC => ?_)
  · let D := C.preimage (Zhj d) (Zhj d).injective.injOn
    have hD : D.map (Zhj d) = C := Zhp ((Zgx _ _ _).mp hC).1
    rw [← hD, Finset.sum_map]
    simp_rw [e, Zhn]
    exact Finset.le_sup (f := fun C => ∑ i ∈ C, Zgq boundary f i) ((hm D).mpr (hD ▸ hC))
  · have h := Finset.le_sup (f := fun C => ∑ i ∈ C, e i) ((hm C).mp hC)
    simpa only [Finset.sum_map, e, Zhn, Zgy] using h
abbrev Zhs {H d : ℕ} (f : Zgo d → Fin (H + 1)) : Prop :=
  ∀ c, (cellOf (Zgp c)).2 ≤ 0 → (f c).val = 0
def Zht {H d : ℕ} (f : Zgo d → Fin (H + 1)) : ℕ :=
  ∑ c, (cellOf (Zgp c)).2.toNat * (f c).val
theorem Zhu {H d : ℕ} (s l : ℕ) (boundary : Fin (d + 1) → ℕ) :
    (∑ h : State H d, Zgs s boundary h * ZbG s 0 l h) =
      ∑ f : Zgo d → Fin (H + 1), ∑ g : Fin l → Column H d,
        if Zhs f ∧
          ZgE (ZgZ d 0 l (Zhk d)) (Zha 0 l (Zhm boundary f) g) H then
          qInt s (Zht f + Zhd 0 l g : ℕ) else 0 := by
  simp_rw [Zgs, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  let S := Zhk d
  let e := Zhm boundary f
  let G (h : State H d) := ∀ r : Fin d, ZaT h r.val = Zgy S e (r.val : ℤ)
  have hold (i : Zad d) (hi : i ∈ S) : i.1 < (0 : ℕ) := (Zhl i).mp hi |>.2
  have hfilter (h : State H d) : (∀ r : Fin d, ZaT h r.val =
      ((Zgr d).filter fun C => ∀ c ∈ C, (r.val : ℤ) ≤ Zag (Zgp c)).sup
        fun C => ∑ c ∈ C, Zgq boundary f c) ↔ G h := by
    unfold G
    simp only [S, e, Zhr]
  change (∑ h : State H d, (if Zhs f ∧
    (∀ C ∈ Zgr d, (∑ c ∈ C, Zgq boundary f c) ≤ H) ∧ _ then
      qInt s (Zht f) else 0) * ZbG s 0 l h) = _
  simp_rw [← Zhq, hfilter]
  by_cases hc : Zhs f
  · have hc' (P : Prop) : Zhs f ∧ P ↔ P := and_iff_right hc
    by_cases hb : ZgE S e H
    · let h := ZgW S e 0 hb
      have hs (r : Fin d) : ZaT h r.val = Zgy S e (r.val : ℤ) := by
        simpa only [zero_add] using ZgX S e 0 hb r
      have he (g : State H d) : G g ↔ g = h := by
        constructor
        · intro hg
          apply ZaS
          intro r
          rw [← ZaU, ← ZaU, hg r, hs r]
        · rintro rfl
          exact hs
      change (∑ g : State H d, (if Zhs f ∧ ZgE S e H ∧ G g then _ else _) * _) = _
      simp only [hc', hb, true_and, he, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hself (r : Fin d) : ZaT h r.val = Zgy S e (((0 : ℕ) : ℤ) + r.val) := by
        simpa only [Nat.cast_zero, zero_add] using hs r
      rw [Zhg s 0 l S e hold hb h hself, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [Nat.cast_add, Zau]
      split_ifs <;> simp
    · have hneg (g : Fin l → Column H d) :
          ¬ ZgE (ZgZ d 0 l S) (Zha 0 l e g) H := by
        intro hh
        apply hb
        apply (ZgR S _ _ (fun i hi => (Zhc 0 l e g i (hold i hi)).symm)).mpr
        exact fun C hC hN => hh C (hC.trans (Zhb ..)) hN
      change (∑ h : State H d, (if Zhs f ∧ ZgE S e H ∧ G h then _ else _) * _) =
        ∑ g : Fin l → Column H d, if Zhs f ∧ ZgE (ZgZ d 0 l S) (Zha 0 l e g) H
          then _ else _
      simp [hc', hb, hneg]
  · have hh (P : Prop) : ¬ (Zhs f ∧ P) := fun h => hc h.1
    simp only [if_neg (hh _), zero_mul, Finset.sum_const_zero]
abbrev Zhv (d l : ℕ) := Zgo d ⊕ (Fin l × Fin (d + 1))
abbrev Grid (H d l : ℕ) := (Zgo d → Fin (H + 1)) × (Fin l → Column H d)
def Zhw {d l : ℕ} : Zhv d l → Zad d
  | .inl c => Zgp c
  | .inr c => (c.1.val, c.2)
def Zhx {H d l : ℕ} (f : Grid H d l) : Zhv d l → Fin (H + 1)
  | .inl c => f.1 c
  | .inr c => f.2 c.1 c.2
def Zhy {d l : ℕ} (c : Zhv d l) : ℤ := (cellOf (Zhw c)).2
def Zhz {H d l : ℕ} (b : Fin (d + 1) → ℕ) (f : Grid H d l) : Zad d → ℕ :=
  Zha 0 l (Zhm b f.1) f.2
def ZhA (d l : ℕ) : Finset (Zad d) := ZgZ d 0 l (Zhk d)
def ZhB {H d l : ℕ} (f : Grid H d l) : ℕ := Zht f.1 + Zhd 0 l f.2
def ZhC {H d l : ℕ} (b : Fin (d + 1) → ℕ) (f : Grid H d l) : Prop :=
  Zhs f.1 ∧ ZgE (ZhA d l) (Zhz b f) H
theorem ZhD {d l : ℕ} : Function.Injective (@Zhw d l) := by
  rintro (p | p) (q | q) he
  · exact congrArg Sum.inl ((Zhj d).injective he)
  · have hh := congrArg Prod.fst he
    change -(p.1.val : ℤ) - 1 = (q.1.val : ℤ) at hh
    omega
  · have hh := congrArg Prod.fst he
    change (p.1.val : ℤ) = -(q.1.val : ℤ) - 1 at hh
    omega
  · have h := congrArg Prod.fst he
    have hh := congrArg (fun z : Zad d => z.2) he
    change (p.1.val : ℤ) = (q.1.val : ℤ) at h
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) hh)
theorem ZhE {d l : ℕ} (i : Zad d) :
    i ∈ ZhA d l ↔ i ∈ Set.range (@Zhw d l) := by
  simp only [ZhA, Zhh, Nat.cast_zero, zero_add]
  constructor
  · rintro (h | ⟨ha, hl⟩)
    · obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp h
      exact ⟨Sum.inl c, rfl⟩
    · exact ⟨Sum.inr (⟨i.1.toNat, by omega⟩, i.2), Prod.ext (Int.toNat_of_nonneg ha) rfl⟩
  · rintro ⟨c | c, rfl⟩
    · exact Or.inl (Finset.mem_map_of_mem (Zhj d) (Finset.mem_univ _))
    · right
      change (0 : ℤ) ≤ c.1.val ∧ (c.1.val : ℤ) < l
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast c.1.isLt⟩
theorem ZhF {d l : ℕ} (i : Zad d) (h : -1 ≤ (cellOf i).2)
    (ht : (cellOf i).2 ≤ l) : i ∈ ZhA d l := by
  rw [ZhA, Zhh, Zhl]
  have hd := i.2.isLt
  simp only [cellOf, Zag] at h ht
  push_cast
  omega
theorem ZhG {d : ℕ} (i : Zad d) :
    (cellOf i).2 % 2 = (i.2.val : ℤ) % 2 := by
  simp only [cellOf, Zag]
  omega
theorem ZhH {H d l : ℕ} (b : Fin (d + 1) → ℕ) (f : Grid H d l) (c : Zhv d l) :
    Zhz b f (Zhw c) =
      if 0 < Zhy c then (Zhx f c).val
      else if -1 ≤ Zhy c then b (Zhw c).2 else 0 := by
  cases c with
  | inl c =>
    change Zha 0 l (Zhm b f.1) f.2 (Zhj d c) = _
    rw [Zhc _ _ _ _ _ (by change -(c.1.val : ℤ) - 1 < 0; omega), Zhn]
    rfl
  | inr c =>
    have hp : 0 < Zhy (Sum.inr c : Zhv d l) := by
      change 0 < (c.1.val : ℤ) + ((c.1.val : ℤ) + c.2.val) + 2
      omega
    rw [if_pos hp]
    change Zha 0 l (Zhm b f.1) f.2 (Zhw (Sum.inr c : Zhv d l)) = _
    rw [Zhi (ha := by change (0 : ℤ) ≤ c.1.val; positivity)
      (hl := by simpa [Zhw] using (show (c.1.val : ℤ) < l by exact_mod_cast c.1.isLt))]
    simp [Zhw, Zhx]
theorem ZhI {H d l : ℕ} (f : Grid H d l) :
    ZhB f = ∑ c : Zhv d l, (Zhy c).toNat * (Zhx f c).val := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type (fun c : Fin l × Fin (d + 1) =>
    (Zhy (Sum.inr c : Zhv d l)).toNat * (Zhx f (Sum.inr c)).val)]
  change Zht f.1 + (∑ i : Fin l, ZgJ (0 + i.val) (f.2 i)) =
    Zht f.1 + ∑ i : Fin l, ∑ j : Fin (d + 1),
      (Zhy (Sum.inr (i, j) : Zhv d l)).toNat * (f.2 i j).val
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold ZgJ
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change 2 * (0 + i.val) + 2 + j.val =
    ((i.val : ℤ) + ((i.val : ℤ) + j.val) + 2).toNat
  omega
theorem ZhJ {H d l : ℕ} (f : Grid H d l) :
    Zhs f.1 ↔ ∀ c, Zhy c ≤ 0 → (Zhx f c).val = 0 := by
  refine ⟨fun h c hc => ?_, fun h c hc => h (Sum.inl c) hc⟩
  cases c with
  | inl c => exact h c hc
  | inr c =>
    change (c.1.val : ℤ) + ((c.1.val : ℤ) + c.2.val) + 2 ≤ 0 at hc
    omega
abbrev Port (d N : ℕ) := Fin (d + 1) × Fin N
def ZhK {d N : ℕ} (p : Port d N) : Cell d := (p.1, (p.2.val : ℤ) + 1)
def ZhL {d N : ℕ} (p : Port d N) : Prop := p.1.val % 2 = (p.2.val + 1) % 2
def ZhM {d l : ℕ} (N : ℕ) (c : Zhv d l) : Prop :=
  0 < Zhy c ∧ Zhy c ≤ N
def toPort {d l N : ℕ} (c : Zhv d l) (h : ZhM N c) : Port d N :=
  ((Zhw c).2, ⟨(Zhy c).toNat - 1, by have := h.1; have := h.2; omega⟩)
theorem ZhN {d l N : ℕ} (c : Zhv d l) (h : ZhM N c) :
    ZhK (toPort c h) = cellOf (Zhw c) := by
  apply Prod.ext
  · rfl
  · change (((Zhy c).toNat - 1 : ℕ) : ℤ) + 1 = Zhy c
    have := h.1
    omega
theorem ZhO {d N : ℕ} (p : Port d N) : ZhL p ↔ Zae (ZhK p) := by
  unfold ZhL Zae ZhK
  simp only
  have hp : -1 ≤ (p.2.val : ℤ) + 1 := by omega
  simp only [hp, true_and]
  omega
theorem ZhP {d l N : ℕ} (c : Zhv d l) (h : ZhM N c) :
    ZhL (toPort c h) := by
  rw [ZhO, ZhN]
  exact ⟨by have := h.1; change -1 ≤ Zhy c; omega, ZhG _⟩
theorem ZhQ {d l N : ℕ} (c c' : Zhv d l) (h : ZhM N c) (h' : ZhM N c')
    (he : toPort c h = toPort c' h') : c = c' := by
  apply ZhD
  have hh := congrArg ZhK he
  rw [ZhN, ZhN] at hh
  exact (Zah _).symm.trans ((congrArg Zaf hh).trans (Zah _))
theorem ZhR {d l N : ℕ} (hl : N ≤ l) (p : Port d N) (hp : ZhL p) :
    ∃ (c : Zhv d l) (hc : ZhM N c), toPort c hc = p := by
  let i := Zaf (ZhK p)
  have hi : cellOf i = ZhK p := Zai _ ((ZhO p).mp hp)
  have hlabel : (cellOf i).2 = (p.2.val : ℤ) + 1 := congrArg Prod.snd hi
  have hN : (p.2.val : ℤ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt p.2.isLt
  have hgrid : i ∈ ZhA d l :=
    ZhF i (by rw [hlabel]; omega) (by rw [hlabel]; omega)
  obtain ⟨c, hc⟩ := (ZhE i).mp hgrid
  have h' : ZhM N c := by unfold ZhM Zhy; rw [hc, hlabel]; omega
  refine ⟨c, h', ?_⟩
  have he : ZhK (toPort c h') = ZhK p := (ZhN c h').trans (hc ▸ hi)
  apply Prod.ext
  · exact congrArg (fun z : Cell d => z.1) he
  · apply Fin.ext
    have hh := congrArg (fun z : Cell d => z.2) he
    change ((toPort c h').2.val : ℤ) + 1 = (p.2.val : ℤ) + 1 at hh
    omega
theorem ZhS {H d l : ℕ} (f : Grid H d l) (c : Zhv d l) (hc : 0 < Zhy c) :
    (Zhx f c).val ≤ ZhB f := by
  rw [ZhI]
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans
    (Finset.single_le_sum (fun i _ => Nat.zero_le ((Zhy i).toNat * (Zhx f i).val)) (Finset.mem_univ c))
theorem ZhT {H d l N : ℕ} (f : Grid H d l) (hw : ZhB f = N)
    (h : Zhs f.1) (c : Zhv d l) (hc : ¬ZhM N c) : (Zhx f c).val = 0 := by
  by_cases ht : 0 < Zhy c
  · have hn : (N : ℤ) < Zhy c := by unfold ZhM at hc; omega
    by_contra hm
    have hw' : (Zhy c).toNat * (Zhx f c).val ≤ N := by
      rw [← hw, ZhI]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le ((Zhy i).toNat * (Zhx f i).val))
        (Finset.mem_univ c)
    have he := Nat.le_mul_of_pos_right (Zhy c).toNat (Nat.pos_of_ne_zero hm)
    omega
  · exact (ZhJ f).mp h c (le_of_not_gt ht)
theorem ZhU {H d l N : ℕ} (hl : N ≤ l) (F : Grid H d l) (f : Zan d N)
    (hF : ∀ c, ¬ ZhM N c → (Zhx F c).val = 0) (hf : ∀ p : Port d N,
      ¬ ZhL p → (f p.1 p.2).val = 0)
    (he : ∀ c (h : ZhM N c), (Zhx F c).val = (f (toPort c h).1 (toPort c h).2).val) :
    ZhB F = weight f := by
  rw [ZhI, weight, ← Fintype.sum_prod_type (fun p : Port d N => (p.2.val + 1) * (f p.1 p.2).val)]
  have hX : retain (@ZhM d l N) ⊆ Finset.univ := Finset.subset_univ _
  have hY : retain (@ZhL d N) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hX, ← Finset.sum_subset hY]
  · refine Finset.sum_bij (fun c hc => toPort c ((ZcA _ _).mp hc)) ?_ ?_ ?_ ?_
    · intro c hc
      exact (ZcA _ _).mpr (ZhP c ((ZcA _ _).mp hc))
    · intro c hc c' hc' he
      exact ZhQ c c' _ _ he
    · intro p hp
      obtain ⟨c, hc, he⟩ := ZhR hl p ((ZcA _ _).mp hp)
      exact ⟨c, (ZcA _ _).mpr hc, he⟩
    · intro c hc
      let h := (ZcA _ _).mp hc
      rw [he c h]
      congr 1
      change (Zhy c).toNat = ((Zhy c).toNat - 1) + 1
      have ht := h.1
      omega
  · intro p _ hp
    rw [hf p (fun h => hp ((ZcA _ _).mpr h)), mul_zero]
  · intro c _ hc
    rw [hF c (fun h => hc ((ZcA _ _).mpr h)), mul_zero]
theorem ZhV {d N : ℕ} (b : Fin (d + 1) → ℕ) (f : Zan d N) (p : Port d N) :
    Zao b f (ZhK p) = (f p.1 p.2).val := by
  have hp : (p.2.val : ℤ) + 1 > 0 := by omega
  have h : (((p.2.val : ℤ) + 1).toNat - 1) = p.2.val := by omega
  unfold Zao ZhK
  dsimp only
  rw [if_neg (not_le_of_gt hp), dif_pos (h ▸ p.2.isLt)]
  exact congrArg (fun j : Fin N => (f p.1 j).val) (Fin.ext h)
theorem ZhW {d N : ℕ} (b : Fin (d + 1) → ℕ) (f : Zan d N) (i : Zad d)
    (hi : (N : ℤ) < (cellOf i).2) : Zao b f (cellOf i) = 0 := by
  have hn : ¬ (cellOf i).2 ≤ 0 := by omega
  have hp : ¬ (cellOf i).2.toNat - 1 < N := by omega
  simp only [Zao, if_neg hn, dif_neg hp]
theorem ZhX {H d l N : ℕ} (b : Fin (d + 1) → ℕ) (F : Grid H d l) (f : Zan d N)
    (hl : N ≤ l) (hF : ∀ c, ¬ ZhM N c → (Zhx F c).val = 0)
    (he : ∀ c (h : ZhM N c), (Zhx F c).val = (f (toPort c h).1 (toPort c h).2).val) :
    ZgE (ZhA d l) (Zhz b F) H ↔
      ∀ p, path p → (∑ r, Zao b f (r, p r)) ≤ H := by
  have ha (i : Zad d) (hi : i ∈ ZhA d l) (hu : Zae (cellOf i)) :
      Zhz b F i = Zao b f (cellOf i) := by
    obtain ⟨c, rfl⟩ := (ZhE i).mp hi
    rw [ZhH]
    by_cases hp : 0 < Zhy c
    · by_cases hc : ZhM N c
      · rw [if_pos hp, ← ZhN c hc, ZhV]
        exact he c hc
      · rw [if_pos hp, hF c hc, ZhW]
        unfold ZhM at hc
        change (N : ℤ) < Zhy c
        omega
    · rw [if_neg hp, if_pos (show -1 ≤ Zhy c from hu.1)]
      exact (if_pos (not_lt.mp hp) : Zao b f (cellOf (Zhw c)) = _).symm
  have hz (i : Zad d) (hi : i ∈ ZhA d l) (hu : ¬ Zae (cellOf i)) : Zhz b F i = 0 := by
    obtain ⟨c, rfl⟩ := (ZhE i).mp hi
    rw [ZhH]
    have hb : ¬ -1 ≤ Zhy c := fun h => hu ⟨h, ZhG _⟩
    simp only [if_neg hb, if_neg (show ¬ 0 < Zhy c by omega)]
  have hbig (i : Zad d) (hi : i ∉ ZhA d l) (hu : Zae (cellOf i)) :
      Zao b f (cellOf i) = 0 := by
    apply ZhW
    by_contra! h
    exact hi (ZhF i hu.1 (h.trans (by exact_mod_cast hl)))
  rw [Zam]
  constructor
  · intro h C hn hc
    let D := C ∩ ZhA d l
    have hDC : D ⊆ C := Finset.inter_subset_left
    have hD' : D ⊆ ZhA d l := Finset.inter_subset_right
    have hh := h D hD' (fun i hi j hj => hn i (hDC hi) j (hDC hj))
    have heq : (∑ i ∈ D, Zhz b F i) = ∑ i ∈ D, Zao b f (cellOf i) :=
      Finset.sum_congr rfl fun i hi => ha i (hD' hi) (hc i (hDC hi))
    rw [← Finset.sum_subset hDC]
    · exact heq ▸ hh
    · intro i hi him
      exact hbig i (fun hii => him (Finset.mem_inter.mpr ⟨hi, hii⟩)) (hc _ hi)
  · intro h C hC hn
    let D := C.filter fun i => Zae (cellOf i)
    have hDC : D ⊆ C := Finset.filter_subset _ _
    have hD (i : Zad d) (hi : i ∈ D) := (Finset.mem_filter.mp hi).2
    have hh := h D (fun i hi j hj => hn i (hDC hi) j (hDC hj)) hD
    have heq : (∑ i ∈ D, Zhz b F i) = ∑ i ∈ D, Zao b f (cellOf i) :=
      Finset.sum_congr rfl fun i hi => ha i (hC (hDC hi)) (hD _ hi)
    rw [← Finset.sum_subset hDC]
    · exact heq.symm ▸ hh
    · intro i hi hni
      exact hz i (hC hi) (fun hpi => hni (Finset.mem_filter.mpr ⟨hi, hpi⟩))
abbrev ArrOf (H d N : ℕ) (b : Fin (d + 1) → ℕ) :=
  {f : Zan d N // Zap H b f}
abbrev GridOf (H d l N : ℕ) (b : Fin (d + 1) → ℕ) :=
  {f : Grid H d l // ZhC b f ∧ ZhB f = N}
def ZhY {d l N : ℕ} (hl : N ≤ l) (p : Port d N) (hp : ZhL p) : Zhv d l :=
  (ZhR hl p hp).choose
theorem ZhZ {d l N : ℕ} (hl : N ≤ l) (p : Port d N) (hp : ZhL p) :
    ∃ h : ZhM N (ZhY hl p hp), toPort (ZhY hl p hp) h = p :=
  (ZhR hl p hp).choose_spec
def Zia {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (F : GridOf H d l N b) :
    Zan d N := fun i j =>
  if hp : ZhL (i, j) then
    ⟨(Zhx F.val (ZhY hl (i, j) hp)).val, by
      obtain ⟨h, _⟩ := ZhZ hl (i, j) hp
      exact Nat.lt_succ_of_le ((ZhS F.val _ h.1).trans F.prop.2.le)⟩
  else 0
theorem Zib {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (F : GridOf H d l N b)
    (c : Zhv d l) (hc : ZhM N c) :
    (Zia hl F (toPort c hc).1 (toPort c hc).2).val = (Zhx F.val c).val := by
  let p := toPort c hc
  have hp : ZhL p := ZhP c hc
  obtain ⟨h, he⟩ := ZhZ hl p hp
  have hh := ZhQ (ZhY hl p hp) c h hc he
  change (Zia hl F p.1 p.2).val = _
  rw [Zia, dif_pos hp]
  change (Zhx F.val (ZhY hl p hp)).val = _
  rw [hh]
theorem Zic {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (F : GridOf H d l N b)
    (p : Port d N) (hp : ¬ ZhL p) :
    (Zia hl F p.1 p.2).val = 0 := by
  unfold Zia
  rw [dif_neg hp]
  rfl
theorem Zid {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (F : GridOf H d l N b) :
    Zap H b (Zia hl F) := by
  have off := ZhT F.val F.prop.2 F.prop.1.1
  have good (c) (hc : ZhM N c) := (Zib hl F c hc).symm
  exact ⟨(ZhU hl F.val (Zia hl F) off (Zic hl F) good).symm.trans F.prop.2,
    fun i j hp => Zic hl F (i, j) hp,
    (ZhX b F.val (Zia hl F) hl off good).mp F.prop.1.2⟩
theorem Zie {H d N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b)
    (p : Port d N) (hp : ZhL p) : (f.val p.1 p.2).val ≤ H := by
  let i := Zaf (ZhK p)
  have he : cellOf i = ZhK p := Zai _ ((ZhO p).mp hp)
  have ht := (Zam (Zao b f.val)).mp f.prop.2.2 {i}
    (by intro a ha b hb; simp only [Finset.mem_singleton] at ha hb; subst a; subst b; exact Or.inl ⟨le_rfl, le_rfl⟩)
    (by intro x hx; rw [Finset.mem_singleton.mp hx, he]; exact (ZhO p).mp hp)
  simpa only [Finset.sum_singleton, he, ZhV] using ht
def Zif {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b)
    (c : Zhv d l) : Fin (H + 1) :=
  if hc : ZhM N c then
    ⟨(f.val (toPort c hc).1 (toPort c hc).2).val,
      Nat.lt_succ_of_le (Zie f _ (ZhP c hc))⟩
  else 0
def Zig {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b) : Grid H d l :=
  (fun c => Zif (l := l) f (Sum.inl c), fun i j => Zif f (Sum.inr (i, j)))
theorem Zih {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b) (c : Zhv d l) :
    Zhx (Zig f) c = Zif f c := by cases c <;> rfl
theorem Zii {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b)
    (c : Zhv d l) (hc : ZhM N c) :
    (Zhx (Zig f) c).val = (f.val (toPort c hc).1 (toPort c hc).2).val := by
  rw [Zih, Zif, dif_pos hc]
theorem Zij {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b)
    (c : Zhv d l) (hc : ¬ ZhM N c) : (Zhx (Zig f) c).val = 0 := by
  rw [Zih, Zif, dif_neg hc]
  rfl
theorem Zik {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (f : ArrOf H d N b) :
    ZhC b (Zig (l := l) f) ∧ ZhB (Zig (l := l) f) = N := by
  refine ⟨⟨(ZhJ _).mpr (fun c hc => Zij f c (fun h => (not_lt_of_ge hc) h.1)), ?_⟩, ?_⟩
  · exact (ZhX b (Zig f) f.val hl (Zij f) (Zii f)).mpr f.prop.2.2
  · exact (ZhU hl (Zig f) f.val (Zij f) (fun p hp => f.prop.2.1 p.1 p.2 hp)
      (Zii f)).trans f.prop.1
theorem Zil {H d l : ℕ} : Function.Injective (@Zhx H d l) := by
  intro F G he
  apply Prod.ext
  · exact funext fun c => congrFun he (Sum.inl c)
  · exact funext fun i => funext fun j => congrFun he (Sum.inr (i, j))
def Zim {H d l N : ℕ} (b : Fin (d + 1) → ℕ) (hl : N ≤ l) :
    GridOf H d l N b ≃ ArrOf H d N b where
  toFun F := ⟨Zia hl F, Zid hl F⟩
  invFun f := ⟨Zig f, Zik hl f⟩
  left_inv F := by
    apply Subtype.ext
    apply Zil
    funext c
    apply Fin.ext
    change (Zhx (Zig ⟨Zia hl F, Zid hl F⟩) c).val = (Zhx F.val c).val
    by_cases h : ZhM N c
    · exact (Zii _ c h).trans (Zib hl F c h)
    · exact (Zij _ c h).trans (ZhT F.val F.prop.2 F.prop.1.1 c h).symm
  right_inv f := by
    apply Subtype.ext
    funext i j
    apply Fin.ext
    let F : GridOf H d l N b := ⟨Zig f, Zik hl f⟩
    let p : Port d N := (i, j)
    change (Zia hl F p.1 p.2).val = _
    by_cases hp : ZhL p
    · obtain ⟨c, hc, he⟩ := ZhR hl p hp
      have hh := (Zib hl F c hc).trans (Zii f c hc)
      rw [he] at hh
      exact hh
    · exact (Zic hl F p hp).trans (f.prop.2.1 i j hp).symm
theorem Zin {H d : ℕ} (s : ℕ) (b : Fin (d + 1) → ℕ) (h : State H d) :
    0 ≤ (Zgs s b h).orderTop := by
  unfold Zgs
  apply ZaC
  intro f _
  split_ifs
  · rw [Zav, ← WithTop.coe_zero, WithTop.coe_le_coe]
    positivity
  · simp
def Zio {H d : ℕ} (s l : ℕ) (b : Fin (d + 1) → ℕ) : Zas :=
  ∑ g : Grid H d l, if ZhC b g then qInt s (ZhB g) else 0
theorem Zip {H d : ℕ} (s l : ℕ) (b : Fin (d + 1) → ℕ) :
    (∑ h : State H d, Zgs s b h * ZbG s 0 l h) = Zio (H := H) s l b := by
  unfold Zio
  rw [Fintype.sum_prod_type, Zhu]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : ZhC b (f, g) <;>
    simp only [ZhC, ZhA, Zhz, ZhB] at h ⊢ <;> simp only [h, if_true, if_false]
theorem Ziq {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℚ) else 0) = (Nat.card {x // p x} : ℚ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
set_option maxHeartbeats 1000000 in
theorem Zir {H d s l : ℕ} (hs : 0 < s) (b : Fin (d + 1) → ℕ) (N : ℕ) :
    (Zio (H := H) s l b).coeff ((s : ℤ) * N) = (Nat.card (GridOf H d l N b) : ℚ) := by
  rw [Zio, HahnSeries.coeff_sum]
  have hn : (s : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  calc
    _ = ∑ f : Grid H d l, if ZhC b f ∧ ZhB f = N then (1 : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : ZhC b f
      · have he : (s : ℤ) * N = (s : ℤ) * ZhB f ↔ ZhB f = N := by
          constructor
          · intro h
            have h' := mul_left_cancel₀ hn h
            exact_mod_cast h'.symm
          · intro h
            rw [h]
        simp only [hf, if_true, true_and, qInt, HahnSeries.coeff_single, he]
      · simp [hf]
    _ = _ := Ziq (fun f : Grid H d l => ZhC b f ∧ ZhB f = N)
theorem Zis {H d s l : ℕ} (b : Fin (d + 1) → ℕ) (z : ℤ)
    (hz : ∀ N : ℕ, z ≠ (s : ℤ) * N) : (Zio (H := H) s l b).coeff z = 0 := by
  rw [Zio, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro f _
  by_cases hf : ZhC b f
  · simp only [if_pos hf, qInt, HahnSeries.coeff_single_of_ne (hz _)]
  · simp [hf]
theorem Zit {H d s : ℕ} (hs : 0 < s) (b : Fin (d + 1) → ℕ) :
    ZaN s (fun N => Nat.card (ArrOf H d N b)) =
      ∑ h : State H d, Zgs s b h * tail s 0 h := by
  apply HahnSeries.ext
  funext z
  let l := z.toNat + 1
  have hsmall : z < Zbx s l :=
    (show z ≤ (z.toNat : ℤ) by omega).trans_lt (by
      simpa only [zero_add, l] using ZbM hs 0 z.toNat)
  have ht := ZbF (ι := State H d) (Zgs s b) (tail s 0) (ZbG s 0 l)
    (Zbx s l) (Zin s b)
    (fun h => by simpa only [zero_add] using ZbN hs 0 l h)
  have hcoeff := HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hsmall).trans_le ht)
  rw [HahnSeries.coeff_sub, sub_eq_zero, Zip] at hcoeff
  rw [hcoeff]
  by_cases hz : z < 0
  · have hw : (ZaN s (fun N => Nat.card (ArrOf H d N b))).coeff z = 0 := by
      change (HahnSeries.ofPowerSeries ℤ ℚ _).coeff z = 0
      rw [HahnSeries.ofPowerSeries_apply]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨N, hN⟩
      change (N : ℤ) = z at hN
      omega
    rw [hw, Zis b z (fun n => ne_of_lt (hz.trans_le (by positivity)))]
  · obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hz)
    have hl : l = M + 1 := by simp [l]
    change (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun m =>
      if s ∣ m then (Nat.card (ArrOf H d (m / s) b) : ℚ) else 0)).coeff (M : ℤ) = _
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    by_cases hdiv : s ∣ M
    · obtain ⟨N, rfl⟩ := hdiv
      rw [if_pos (dvd_mul_right s N), Nat.mul_div_cancel_left N hs, Nat.cast_mul, Zir hs b N]
      have hN : N ≤ l := (Nat.le_mul_of_pos_left N hs).trans (by rw [hl]; omega)
      rw [Nat.card_congr (Zim b hN)]
    · rw [if_neg hdiv, Zis b (M : ℤ)]
      intro N hN
      exact hdiv ⟨N, by exact_mod_cast hN⟩
theorem Ziu {n : ℕ} (kind : Family) (hn : 0 < rowGap kind n)
    (k : Fin (n + 1) → ℕ) (s : ℕ) (hs : 0 < s) :
    ZaN s (Zaq kind k) = ∑ h, Zgt kind k s h * tail s 0 h := by
  exact Zit hs (Zac kind k)
def Ziv {N : ℕ} (m : ℤ) : Fin N → Zas :=
  fun r => if (r.val : ℤ) = m then 1 else 0
def rowU {N : ℕ} (s : ℕ) (R m : ℤ) : Fin N → Zas :=
  if R = -1 then Ziv m - qInt s 1 • Ziv (m + 1)
  else fun r => (∏ j ∈ Finset.range R.toNat, (1 - (PowerSeries.X : PowerSeries Zas) *
    PowerSeries.C (qInt s (-(j : ℤ))))) |> fun p =>
      if m ≤ (r.val : ℤ) then PowerSeries.coeff ((r.val : ℤ) - m).toNat (PowerSeries.invOfUnit p 1)
      else 0
section Reflected
open PowerSeries (C rescale invOfUnit constantCoeff)
def rf (s : ℕ) (e : ℤ) : PowerSeries Zas :=
  1 - C (qInt s e) * PowerSeries.X
def rd (s : ℕ) (R : ℤ) (n : ℕ) : PowerSeries Zas :=
  ∏ j ∈ Finset.range n, rf s (-R - j)
def rk (s : ℕ) (R : ℤ) : PowerSeries Zas :=
  if R = -1 then rf s 1 else invOfUnit (rd s 0 R.toNat) 1
def rg (s : ℕ) (R : ℤ) (m : ℕ) : PowerSeries Zas :=
  PowerSeries.X ^ m * rk s R
theorem Ziw (s : ℕ) (R : ℤ) (n : ℕ) :
    constantCoeff (rd s R n) = 1 := by simp [rd, rf]
theorem rd_inv (s : ℕ) (R : ℤ) (n : ℕ) :
    rd s R n * invOfUnit (rd s R n) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (Ziw s R n)
theorem Zix (s : ℕ) (b e : ℤ) :
    rescale (qInt s b) (rf s e) = rf s (b + e) := by
  have hc : rescale (qInt s b) (C (qInt s e)) = C (qInt s e) := by
    ext n
    cases n <;> simp
  rw [rf, map_sub, map_one, map_mul, hc, PowerSeries.rescale_X, ← mul_assoc, ← map_mul,
    ← Zau, add_comm e, rf]
theorem Ziy (s n : ℕ) :
    rescale (qInt s 1) (rd s 0 (n + 1)) = rf s 1 * rd s 0 n := by
  unfold rd
  rw [Finset.prod_range_succ', map_mul, map_prod]
  simp only [Zix, Nat.cast_zero, sub_zero, neg_zero, zero_sub, add_zero]
  rw [mul_comm _ (rf s 1)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  push_cast
  ring
theorem Ziz (s : ℕ) {R : ℤ} (h : 1 ≤ R) :
    rf s 1 * rf s (2 - R) * rescale (qInt s 1) (rk s R) = rk s (R - 2) := by
  have hi := congrArg (rescale (qInt s 1)) (rd_inv s 0 R.toNat)
  rw [map_mul, map_one] at hi
  by_cases hR : R = 1
  · subst R
    change rf s 1 * rf s 1 * rescale (qInt s 1) (invOfUnit (rd s 0 1) 1) = rf s 1
    rw [show (1 : ℤ).toNat = 0 + 1 by decide, Ziy] at hi
    rw [show rd s 0 0 = 1 by simp [rd], mul_one] at hi
    rw [mul_assoc, hi, mul_one]
  · have hn : 2 ≤ R := by omega
    have ht : R.toNat = (R - 2).toNat + 1 + 1 := by omega
    have he : 2 - R = -((R - 2).toNat : ℤ) := by omega
    have hd : rd s 0 ((R - 2).toNat + 1) = rd s 0 (R - 2).toNat * rf s (2 - R) := by
      rw [rd, Finset.prod_range_succ, he]
      simp [rd]
    rw [rk, rk, if_neg (by omega), if_neg (by omega)]
    rw [ht, Ziy, hd] at hi
    have hu := rd_inv s 0 (R - 2).toNat
    calc
      _ = invOfUnit (rd s 0 (R - 2).toNat) 1 *
          ((rf s 1 * (rd s 0 (R - 2).toNat * rf s (2 - R))) *
          rescale (qInt s 1) (invOfUnit (rd s 0 R.toNat) 1)) := by
            calc
              _ = 1 * (rf s 1 * rf s (2 - R) * _) := (one_mul _).symm
              _ = _ := by rw [← hu]; ring
      _ = _ := by rw [← ht] at hi; rw [hi, mul_one]
theorem ZiA {N : ℕ} (s : ℕ) (R : ℤ) (m : ℕ) (r : Fin N) :
    rowU s R (m : ℤ) r = PowerSeries.coeff r.val (rg s R m) := by
  rw [rowU, rg, rk]
  by_cases hR : R = -1
  · rw [if_pos hR, if_pos hR]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Ziv, rf, mul_sub, mul_one,
      map_sub, PowerSeries.coeff_X_pow]
    rw [show PowerSeries.X ^ m * (C (qInt s 1) * PowerSeries.X) =
      C (qInt s 1) * PowerSeries.X ^ (m + 1) by rw [pow_succ]; ring]
    have he : ((r.val : ℤ) = (m : ℤ) + 1) ↔ r.val = m + 1 := by omega
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Nat.cast_inj, he]
  · rw [if_neg hR, if_neg hR, PowerSeries.coeff_X_pow_mul']
    have hd : (∏ j ∈ Finset.range R.toNat,
        (1 - (PowerSeries.X : PowerSeries Zas) * C (qInt s (-(j : ℤ))))) =
        rd s 0 R.toNat := by simp [rd, rf, mul_comm]
    rw [hd]
    simp only [Nat.cast_le, show ((r.val : ℤ) - m).toNat = r.val - m by omega]
theorem ZiB (R m : ℤ) (ss : ℕ) (hR : 1 ≤ R) (hm : 0 < m) :
    C (qInt ss (-1)) * (rf ss 1 * rf ss (2 - R)) *
      rescale (qInt ss 1) (rg ss R m.toNat) =
    C (qInt ss (m - 1)) * (PowerSeries.X * rg ss (R - 2) (m - 1).toNat) := by
  rw [rg, rg, map_mul, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, Zax,
    one_mul]
  have hc : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
  have hn : (m - 1).toNat + 1 = m.toNat := by omega
  rw [hc]
  have he : C (qInt ss (-1)) * C (qInt ss m) = C (qInt ss (m - 1)) := by
    rw [← map_mul, ← Zau, show -1 + m = m - 1 by omega]
  calc
    _ = (C (qInt ss (-1)) * C (qInt ss m)) * (PowerSeries.X ^ m.toNat *
        (rf ss 1 * rf ss (2 - R) * rescale (qInt ss 1) (rk ss R))) := by ring
    _ = _ := by rw [he, Ziz ss hR, ← hn, pow_succ]; ring
theorem ZiC (s : ℕ) (R : ℤ) (r : ℕ) (f : PowerSeries Zas)
    (hf : PowerSeries.coeff 0 f = 0) :
    PowerSeries.coeff (r + 1)
      (C (qInt s (-1)) * (rf s 1 * rf s (2 - R)) * rescale (qInt s 1) f) =
    qInt s r * (PowerSeries.coeff (r + 1) f +
      (if r = 0 then 0 else qInt s (1 - R) * PowerSeries.coeff (r - 1) f) -
      (1 + qInt s (1 - R)) * PowerSeries.coeff r f) := by
  let g := rescale (qInt s 1) f
  have hu : qInt s (2 - R) = qInt s 1 * qInt s (1 - R) := by
    rw [← Zau]; congr 1; ring
  rw [show C (qInt s (-1)) * (rf s 1 * rf s (2 - R)) * g =
      C (qInt s (-1)) * g -
        C (1 + qInt s (1 - R)) * (PowerSeries.X * g) +
        C (qInt s (2 - R)) * (PowerSeries.X ^ 2 * g) by
        dsimp [rf]
        rw [map_add, map_one, hu, map_mul]
        have he : qInt s (-1) * qInt s 1 = 1 := by rw [← Zau]; simp [Zat]
        have he' : C (qInt s (-1)) * C (qInt s 1) = 1 := by rw [← map_mul, he, map_one]
        calc
          _ = C (qInt s (-1)) * g -
              C (qInt s (-1)) * C (qInt s 1) *
                (1 + C (qInt s (1 - R))) * (PowerSeries.X * g) +
              C (qInt s (-1)) * C (qInt s 1) *
                (C (qInt s 1) * C (qInt s (1 - R))) * (PowerSeries.X ^ 2 * g) := by ring
          _ = _ := by rw [he', one_mul, one_mul]]
  have hx : PowerSeries.coeff (r + 1) (PowerSeries.X * g) = PowerSeries.coeff r g := by
    simpa only [pow_one] using PowerSeries.coeff_X_pow_mul g 1 r
  rw [map_add, map_sub]
  simp only [PowerSeries.coeff_C_mul, hx, PowerSeries.coeff_X_pow_mul', g,
    PowerSeries.coeff_rescale, Zax, one_mul]
  have hq : qInt s (-1) * qInt s ((r + 1 : ℕ) : ℤ) = qInt s r := by
    rw [← Zau]; congr 1; push_cast; ring
  rw [← mul_assoc, hq]
  by_cases h : r = 0
  · subst r
    simp [hf]
  · rw [if_neg h, if_pos (show 2 ≤ r + 1 by omega)]
    have he : qInt s (2 - R) * qInt s ((r + 1 - 2 : ℕ) : ℤ) =
        qInt s r * qInt s (1 - R) := by
      rw [← Zau, ← Zau]; congr 1; omega
    rw [← mul_assoc (qInt s (2 - R)), he, show r + 1 - 2 = r - 1 by omega]
    ring
theorem ZiD (H d s : ℕ) (R m : ℤ) (hR : 1 ≤ R) (hm : 0 < m)
    (r : ℕ) (hrN : r < H + d) :
    (∑ i : Fin (H + d + 1), rowU s R m i *
      (ZbT s (qInt s (1 - R)) r).coeff i.val) =
      qInt s (m - 1) * PowerSeries.coeff r (rg s (R - 2) (m - 1).toNat) := by
  have hm' : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm.le
  let f := rg s R m.toNat
  have hr := congrArg (PowerSeries.coeff (r + 1)) (ZiB R m s hR hm)
  have h0 : PowerSeries.coeff 0 f = 0 := by
    simp [f, rg, PowerSeries.coeff_X_pow_mul', show ¬ m.toNat ≤ 0 by omega]
  change PowerSeries.coeff (r + 1)
    (C (qInt s (-1)) * (rf s 1 * rf s (2 - R)) * rescale (qInt s 1) f) = _ at hr
  have hx : PowerSeries.coeff (r + 1) (PowerSeries.X * rg s (R - 2) (m - 1).toNat) =
      PowerSeries.coeff r (rg s (R - 2) (m - 1).toNat) := by
    simpa only [pow_one] using PowerSeries.coeff_X_pow_mul (rg s (R - 2) (m - 1).toNat) 1 r
  rw [ZiC s R r f h0, PowerSeries.coeff_C_mul, hx] at hr
  let W (p : Polynomial Zas) := ∑ i : Fin (H + d + 1),
      PowerSeries.coeff i.val f * p.coeff i.val
  have hwC (a : Zas) (p : Polynomial Zas) : W (Polynomial.C a * p) = a * W p := by
    simp only [W, Polynomial.coeff_C_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hwA (p q : Polynomial Zas) : W (p + q) = W p + W q := by
    simp only [W, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]
  have hwS (p q : Polynomial Zas) : W (p - q) = W p - W q := by
    simp only [W, Polynomial.coeff_sub, mul_sub, Finset.sum_sub_distrib]
  have hwX (i : ℕ) (hi : i < H + d + 1) :
      W (Polynomial.X ^ i) = PowerSeries.coeff i f := by
    unfold W
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (H + d + 1))]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Fin.ext he)), mul_zero]
    · simp
  have heval (i : Fin (H + d + 1)) : rowU s R m i = PowerSeries.coeff i.val f := by
    rw [← hm']
    exact ZiA s R m.toNat i
  simp_rw [heval]
  change W _ = _
  rw [ZbT, hwC, hwS, hwA, hwX _ (by omega), hwC, hwX _ (by omega)]
  by_cases he : r = 0
  · rw [if_pos he, show W 0 = 0 by simp [W]]
    simpa only [if_pos he] using hr
  · rw [if_neg he, hwC, hwX _ (by omega)]
    simpa only [if_neg he] using hr
def rpoly (s : ℕ) (a : ℕ → ℤ) (n : ℕ) : Polynomial Zas :=
  ∏ j ∈ Finset.range n, (1 - Polynomial.C (qInt s (a j)) * Polynomial.X)
theorem ZiE (c : Zas) :
    (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
  Polynomial.natDegree_sub_le_of_le (p := (1 : Polynomial Zas))
    (q := Polynomial.C c * Polynomial.X) (m := 1) (n := 1)
    (by rw [Polynomial.natDegree_one]; omega)
    ((Polynomial.natDegree_C_mul_le _ _).trans_eq Polynomial.natDegree_X)
theorem ZiF (s : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    (rpoly s a n).natDegree ≤ n := by
  induction n with
  | zero => simp [rpoly]
  | succ n ih =>
    unfold rpoly
    rw [Finset.prod_range_succ]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih (ZiE _))
theorem ZiG (s : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    (rpoly s a n).reflect n =
      Polynomial.C ((-1 : Zas) ^ n * qInt s (∑ j ∈ Finset.range n, a j)) *
      rpoly s (fun j => -a j) n := by
  have hp (e : ℤ) : (1 - Polynomial.C (qInt s e) * Polynomial.X).reflect 1 =
      Polynomial.C (-qInt s e) * (1 - Polynomial.C (qInt s (-e)) * Polynomial.X) := by
    simp only [Polynomial.reflect_sub, Polynomial.reflect_C_mul, Polynomial.reflect_one_X]
    rw [show (1 : Polynomial Zas).reflect 1 = Polynomial.X by
      simpa using (Polynomial.reflect_C (1 : Zas) 1)]
    have he : -qInt s e * qInt s (-e) = -1 := by rw [neg_mul, ← Zau]; simp [Zat]
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, he]
    simp only [map_neg, map_one, neg_one_mul]
    ring
  induction n with
  | zero => simp [rpoly, Zat]
  | succ n ih =>
    have h (b : ℕ → ℤ) : rpoly s b (n + 1) =
        rpoly s b n * (1 - Polynomial.C (qInt s (b n)) * Polynomial.X) := by
      simp only [rpoly, Finset.prod_range_succ]
    rw [h a, h (fun j => -a j), Polynomial.reflect_mul _ _ (ZiF s a n)
      (ZiE _), ih, hp, Finset.sum_range_succ, Zau, pow_succ]
    simp only [map_mul, map_neg, map_one]
    ring
theorem ZiH (s : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    (↑(rpoly s a n) : PowerSeries Zas) = ∏ j ∈ Finset.range n, rf s (a j) := by
  have hs (p q : Polynomial Zas) : (↑(p - q) : PowerSeries Zas) = p - (q : PowerSeries Zas) := by
    ext n
    simp only [Polynomial.coeff_coe, map_sub, Polynomial.coeff_sub]
  induction n with
  | zero => simp [rpoly]
  | succ n ih =>
    rw [show rpoly s a (n + 1) =
      rpoly s a n * (1 - Polynomial.C (qInt s (a n)) * Polynomial.X) by
        simp only [rpoly, Finset.prod_range_succ],
      Polynomial.coe_mul, ih, Finset.prod_range_succ]
    simp only [rf, hs, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
theorem ZiI (H d s : ℕ) :
    (↑((ZbU H d s).reflect (H + d)) : PowerSeries Zas) =
      C ((-1 : Zas) ^ d * qInt s (d.choose 2 : ℤ)) * rd s 0 d := by
  unfold ZbU
  rw [Polynomial.reflect_mul _ _ (by simp) (Zck _ _),
    Polynomial.reflect_monomial, Polynomial.revAt_le (Nat.le_refl H), Nat.sub_self, pow_zero, one_mul]
  change (↑((rpoly s (fun j => (j : ℤ)) d).reflect d) : PowerSeries Zas) = _
  rw [ZiG]
  have hs : (∑ j ∈ Finset.range d, (j : ℤ)) = (d.choose 2 : ℤ) := by
    rw [← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]
  simp [hs, ZiH, rd]
theorem ZiJ (s R L : ℕ) :
    rd s 0 (R + L) = rd s 0 R * rd s (R : ℤ) L := by
  simp only [rd, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  push_cast
  ring
theorem ZiK (s R L i : ℕ) (hi : i ≤ L) :
    PowerSeries.coeff (L - i) (rd s (R : ℤ) L) =
      ((-1 : Zas) ^ L *
        qInt s (-(R : ℤ) * L - L.choose 2 + (2 * (R : ℤ) + L - 1) * i)) *
        PowerSeries.coeff i (rd s (R : ℤ) L) := by
  let a (j : ℕ) := -(R : ℤ) - j
  let b := 2 * (R : ℤ) + L - 1
  have hr : (↑(rpoly s a L) : PowerSeries Zas) = rd s R L := ZiH s a L
  have hb : (↑(rpoly s (fun j => -a j) L) : PowerSeries Zas) =
      rescale (qInt s b) (rd s R L) := by
    rw [ZiH, ← Finset.prod_range_reflect (fun j => rf s (-a j)) L, rd, map_prod]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Zix, show b + (-(R : ℤ) - j) = -a (L - 1 - j) by
      dsimp [b, a]
      have hj' := Finset.mem_range.mp hj
      push_cast [Nat.cast_sub (show L - 1 ≥ j by omega), Nat.cast_sub (show L ≥ 1 by omega)]
      ring]
  have he := congrArg (fun p : Polynomial Zas => p.coeff i) (ZiG s a L)
  change ((rpoly s a L).reflect L).coeff i = _ at he
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le hi, Polynomial.coeff_C_mul] at he
  rw [← Polynomial.coeff_coe (rpoly s a L) (L - i),
    ← Polynomial.coeff_coe (rpoly s (fun j => -a j) L) i] at he
  rw [hr, hb, PowerSeries.coeff_rescale, Zax] at he
  have hsum : (∑ j ∈ Finset.range L, a j) = -(R : ℤ) * L - L.choose 2 := by
    have h : (∑ j ∈ Finset.range L, (j : ℤ)) = (L.choose 2 : ℤ) := by
      rw [← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]
    simp [a, Finset.sum_sub_distrib, h, nsmul_eq_mul, mul_comm]
  rw [hsum, ← mul_assoc, mul_assoc ((-1 : Zas) ^ L), ← Zau] at he
  exact he
theorem ZiL (H d s R : ℕ) (hR : R ≤ d) (m : ℤ) (hm : 0 ≤ m) :
    (∑ i : Fin (H + d + 1),
      rowU s (R : ℤ) m i * (ZbU H d s).coeff i.val) =
      ((-1 : Zas) ^ d * qInt s (d.choose 2 : ℤ)) *
        PowerSeries.coeff (H + d) (PowerSeries.X ^ m.toNat * rd s R (d - R)) := by
  let N := H + d
  let f := rg s R m.toNat
  let p := ZbU H d s
  let c := (-1 : Zas) ^ d * qInt s (d.choose 2 : ℤ)
  have hm' : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
  have heval (i : Fin (N + 1)) : rowU s R m i = PowerSeries.coeff i.val f := by
    rw [← hm']
    exact ZiA s R m.toNat i
  simp_rw [heval]
  change (∑ i : Fin (N + 1), PowerSeries.coeff i.val f * p.coeff i.val) = _
  calc
    _ = PowerSeries.coeff N (f * (↑(p.reflect N) : PowerSeries Zas)) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun j => PowerSeries.coeff j.1 f * PowerSeries.coeff j.2 (↑(p.reflect N) : PowerSeries Zas)),
        Fin.sum_univ_eq_sum_range (fun i : ℕ => PowerSeries.coeff i f * p.coeff i)]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Polynomial.coeff_coe, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le _ _),
        Nat.sub_sub_self hi']
    _ = _ := by
      rw [show (↑(p.reflect N) : PowerSeries Zas) = C c * rd s 0 d from ZiI H d s]
      have hp : rd s 0 d = rd s 0 R * rd s R (d - R) := by
        conv_lhs => rw [← Nat.add_sub_of_le hR]
        exact ZiJ s R (d - R)
      have hi : invOfUnit (rd s 0 R) 1 * rd s 0 R = 1 := by rw [mul_comm, rd_inv]
      dsimp [f, rg, rk]
      rw [hp]
      rw [show PowerSeries.X ^ m.toNat * invOfUnit (rd s 0 R) 1 *
          (C c * (rd s 0 R * rd s R (d - R))) =
          C c * ((PowerSeries.X ^ m.toNat * rd s R (d - R)) *
            (invOfUnit (rd s 0 R) 1 * rd s 0 R)) by ring,
        hi, mul_one, PowerSeries.coeff_C_mul]
def ZiM (H d : ℕ) (R : ℤ) : ℤ := 2 * (H : ℤ) + d + R
def rAlpha (H d s : ℕ) (R m : ℤ) : Zas :=
  (-1) ^ ((d : ℤ) - R).toNat * qInt s (((d + R - 1) * (2 * m - ZiM H d R)) / 2)
theorem ZiN (s R L n : ℕ) (h : L < n) :
    PowerSeries.coeff n (rd s (R : ℤ) L) = 0 := by
  have he : (↑(rpoly s (fun j => -(R : ℤ) - j) L) : PowerSeries Zas) = rd s R L :=
    ZiH _ _ _
  rw [← he, Polynomial.coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((ZiF _ _ _).trans_lt h)
theorem ZiO (H d s R : ℕ) (hR : R ≤ d) (m : ℤ)
    (hm : 0 ≤ m) (hm' : m ≤ ZiM H d R) :
    PowerSeries.coeff (H + d) (PowerSeries.X ^ m.toNat * rd s R (d - R)) =
      rAlpha H d s R m *
        PowerSeries.coeff (H + d)
          (PowerSeries.X ^ (ZiM H d R - m).toNat * rd s R (d - R)) := by
  let N := H + d
  let L := d - R
  let c := ZiM H d R
  have hc : c = (N : ℤ) + N - L := by dsimp [c, N, L, ZiM]; omega
  change PowerSeries.coeff N (PowerSeries.X ^ m.toNat * rd s R L) =
    rAlpha H d s R m * PowerSeries.coeff N (PowerSeries.X ^ (c - m).toNat * rd s R L)
  simp only [PowerSeries.coeff_X_pow_mul']
  by_cases h₁ : m.toNat ≤ N
  · rw [if_pos h₁]
    by_cases h₂ : (c - m).toNat ≤ N
    · rw [if_pos h₂]
      let i := N - m.toNat
      have hi : i ≤ L := by dsimp [i]; omega
      have he : N - (c - m).toNat = L - i := by dsimp [i]; omega
      rw [he, ZiK s R L i hi]
      have hL : (L : ℤ) = (d : ℤ) - R := by dsimp [L]; omega
      have hI : (i : ℤ) = (N : ℤ) - m := by dsimp [i]; omega
      have h2 := ZdO L
      let v : ℤ := -(R : ℤ) * L - L.choose 2 + (2 * (R : ℤ) + L - 1) * i
      let u : ℤ := (d + R - 1) * (2 * m - c)
      have hv : 2 * v = -u := by
        dsimp [v, u]
        rw [hI, hc]
        nlinarith only [hL, h2, congrArg (fun x : ℤ => x * (2 * m - (N : ℤ) - N + L)) hL]
      have hu : u / 2 + v = 0 := by omega
      have hp : ((d : ℤ) - R).toNat = L := by omega
      change _ = ((-1 : Zas) ^ ((d : ℤ) - R).toNat * qInt s (u / 2)) *
        (((-1 : Zas) ^ L * qInt s v) * PowerSeries.coeff i (rd s R L))
      rw [hp, ← mul_assoc, mul_mul_mul_comm, ← Zau, hu, Zat, mul_one,
        ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [if_neg h₂, mul_zero, ZiN s R L _ (by omega)]
  · rw [if_neg h₁]
    by_cases h₂ : (c - m).toNat ≤ N
    · rw [if_pos h₂, ZiN s R L _ (by omega), mul_zero]
    · rw [if_neg h₂, mul_zero]
theorem ZiP (H d s : ℕ) (R m : ℤ)
    (hR : 0 ≤ R ∧ R ≤ (d : ℤ)) (hm : 0 ≤ m ∧ m ≤ ZiM H d R) :
    (∑ i : Fin (H + d + 1),
      (rowU s R m i - rAlpha H d s R m * rowU s R (ZiM H d R - m) i) *
      (ZbU H d s).coeff i.val) = 0 := by
  rw [← Int.toNat_of_nonneg hR.1] at hm ⊢
  have h : R.toNat ≤ d := by omega
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc (rAlpha H d s _ _), ← Finset.mul_sum,
    ZiL H d s _ h _ hm.1]
  rw [ZiL H d s _ h _ (by omega)]
  rw [ZiO H d s _ h _ hm.1 hm.2]
  ring
theorem ZiQ (H d s : ℕ) (R m : ℤ) (hR : R ≤ (d : ℤ)) :
    rAlpha H d s R m * qInt s (ZiM H d R - m - 1) =
      qInt s (m - 1) * rAlpha H d s (R - 2) (m - 1) := by
  let w := 2 * m - ZiM H d R
  have hw : 2 * (m - 1) - ZiM H d (R - 2) = w := by dsimp [w, ZiM]; ring
  have hp : ((d : ℤ) - (R - 2)).toNat = ((d : ℤ) - R).toNat + 2 := by omega
  have he : ((d + R - 1) * w) / 2 + (ZiM H d R - m - 1) =
      (m - 1) + ((d + (R - 2) - 1) * w) / 2 := by
    rw [show (d + (R - 2) - 1) * w = (d + R - 1) * w - 2 * w by ring]
    dsimp [w]
    omega
  unfold rAlpha
  rw [hw, hp, pow_add, neg_one_sq, mul_one, mul_assoc, ← Zau, he, Zau]
  ring
theorem ZiR {N s : ℕ} (R m : ℤ) (i : Fin N) :
    rowU s R m i.castSucc = rowU s R m i := by
  by_cases h : R = -1 <;> simp only [rowU, h, if_true, if_false, Pi.smul_apply,
    Pi.sub_apply, Ziv, Fin.val_castSucc]
end Reflected
def ZiS (H d s : ℕ) (R m : ℤ) : Fin (H + d) → Zas :=
  rowU s R m - rAlpha H d s R m • rowU s R (ZiM H d R - m)
theorem ZiT {H d s : ℕ} (_hs : 0 < s) (R m : ℤ)
    (hR : 1 ≤ R ∧ R ≤ (d : ℤ)) (hm : 0 < m ∧ m < 2 * (H : ℤ) + d + R) :
    Matrix.vecMul (ZiS H d s R m) (ZbY H d s (qInt s (1 - R))) =
      qInt s (m - 1) • ZiS H d s (R - 2) (m - 1) := by
  funext r
  let N := H + d
  let c := ZiM H d R
  let y := qInt s (1 - R)
  let u (i : Fin (N + 1)) := rowU s R m i - rAlpha H d s R m * rowU s R (c - m) i
  let p := ZbU H d s
  let P := ZbT s y r.val
  let B := ZbV H d s y r.val
  let a := P.coeff N / p.coeff N
  have hc : 0 < c - m := by dsimp [c, ZiM]; omega
  have hp := ZiP H d s R m ⟨by omega, hR.2⟩
    ⟨hm.1.le, by dsimp [ZiM]; omega⟩
  have hz : B.coeff N = 0 :=
    (Polynomial.degree_lt_iff_coeff_zero _ _).mp (Zex y r.isLt) N le_rfl
  have hu (i : Fin N) : u i.castSucc = ZiS H d s R m i := by
    simp only [u, c, ZiS, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ZiR]
  rw [Matrix.vecMul_apply_eq_sum]
  simp_rw [← hu]
  change (∑ i : Fin N, u i.castSucc * B.coeff i.val) = _
  have h : (∑ i : Fin (N + 1), u i * B.coeff i.val) =
      ∑ i : Fin N, u i.castSucc * B.coeff i.val := by
    rw [Fin.sum_univ_castSucc]
    simp [hz]
  rw [← h]
  have ht (i : ℕ) : B.coeff i = P.coeff i - a * p.coeff i := by
    change (P - Polynomial.C a * p).coeff i = _
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  simp_rw [ht, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ a, ← Finset.mul_sum]
  change (∑ i : Fin (N + 1), u i * P.coeff i.val) -
    a * (∑ i : Fin (N + 1), u i * p.coeff i.val) = _
  rw [hp, mul_zero, sub_zero]
  simp only [u, sub_mul, Finset.sum_sub_distrib, mul_assoc (rAlpha H d s _ _), ← Finset.mul_sum, P, y]
  rw [ZiD H d s R m hR.1 hm.1 r.val r.isLt,
    ZiD H d s R (c - m) hR.1 hc r.val r.isLt, ← mul_assoc, ZiQ H d s R m hR.2]
  have hc' : ZiM H d (R - 2) - (m - 1) = c - m - 1 := by dsimp [c, ZiM]; ring
  have hm' : ((m - 1).toNat : ℤ) = m - 1 := by omega
  have hm'' : ((c - m - 1).toNat : ℤ) = c - m - 1 := by omega
  simp only [ZiS, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hc']
  rw [show rowU s (R - 2) (m - 1) r =
    PowerSeries.coeff r.val (rg s (R - 2) (m - 1).toNat) from
      hm' ▸ ZiA s (R - 2) (m - 1).toNat r,
    show rowU s (R - 2) (c - m - 1) r =
    PowerSeries.coeff r.val (rg s (R - 2) (c - m - 1).toNat) from
      hm'' ▸ ZiA s (R - 2) (c - m - 1).toNat r]
  ring
def ZiU {H d : ℕ} (h : State H d) (i : Fin d) : ℕ :=
  i.val + (H - (h.val i).val)
theorem ZiV {H d : ℕ} (h : State H d) (i : Fin d) :
    (Zbk (Zbe h) i).val = ZiU h i := by
  let e : Fin d ↪o Fin (H + d) := OrderEmbedding.ofStrictMono
    (fun j => ⟨ZiU h j, by unfold ZiU; have := j.isLt; omega⟩)
    (fun a b hab => by
      have hh : (h.val b).val ≤ (h.val a).val := h.prop hab.le
      exact Nat.add_lt_add_of_lt_of_le hab (Nat.sub_le_sub_left hh H))
  have he : Zbk (Zbe h) = e := by
    unfold Zbk
    symm
    apply Finset.orderEmbOfFin_unique'
    intro j
    rw [Zbj, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hj
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hj
    have hv : ZaY h k.rev + k.val = ZiU h j := congrArg Fin.val hk
    have hh : (h.val j).val ≤ H := by have := (h.val j).isLt; omega
    have hr := Fin.val_rev k
    have hconj := Zbd h k.rev j
    unfold ZiU at hv
    omega
  rw [he]
  rfl
def ZiW {H d : ℕ} (h : State H d) (R c : ℕ) : State (H + c) d := by
  refine ⟨fun j => ⟨ZaT h j.val + if j.val < R then c else 0, ?_⟩, ?_⟩
  · have hj := (h.val j).isLt
    simp only [ZaT, dif_pos j.isLt]
    change (h.val j).val + _ < _
    split_ifs <;> omega
  · intro i j hij
    have hji : (h.val j).val ≤ (h.val i).val := h.prop hij
    change ZaT h j.val + (if j.val < R then c else 0) ≤
      ZaT h i.val + (if i.val < R then c else 0)
    have hij' : i.val ≤ j.val := hij
    simp only [ZaT, dif_pos i.isLt, dif_pos j.isLt]
    change (h.val j).val + (if j.val < R then c else 0) ≤
      (h.val i).val + (if i.val < R then c else 0)
    split_ifs <;> omega
def ZiX {H d : ℕ} (β : State H d → Zas) (R c : ℕ) : State (H + c) d → Zas :=
  fun g => ∑ h, if ZiW h R c = g then β h else 0
def ZiY {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas) : State H d → Zas :=
  fun h => (F.submatrix id (Zbe h).1).det
def ZiZ {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas) (s R c : ℕ) :
    Matrix (Fin (H + c)) (Fin (H + c + d)) Zas := fun i j =>
  if hi : i.val < c then rowU s R (R + i.val : ℕ) j
  else if hj : c ≤ j.val then F ⟨i.val - c, by omega⟩ ⟨j.val - c, by omega⟩
  else 0
def Zja (s R m : ℕ) : Polynomial Zas →ₗ[Zas] Zas :=
  Zey (fun i => PowerSeries.coeff i (rg s R m))
theorem Zjb {N s R m : ℕ} (p : Polynomial Zas) (hp : p.degree < N) :
    Zja s R m p = ∑ i : Fin N, rowU s (R : ℤ) (m : ℤ) i * p.coeff i.val := by
  unfold Zja
  rw [Zez _ p hp]
  exact Finset.sum_congr rfl (fun i _ => by rw [ZiA, mul_comm])
theorem Zjc (s R m k : ℕ) :
    Zja s R m (Polynomial.X ^ k * newton s R) =
      if m = k + R then (-1 : Zas) ^ R * qInt s (R.choose 2 : ℤ) else 0 := by
  have hp : (ZbU k R s).degree < ((k + R + 1 : ℕ) : WithBot ℕ) := by
    apply (Polynomial.degree_lt_iff_coeff_zero _ _).mpr
    intro i hi
    have hk : k ≤ i := by omega
    rw [ZbU, Polynomial.coeff_X_pow_mul', if_pos hk]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zck s R).trans_lt (by omega))
  change Zja s R m (ZbU k R s) = _
  rw [Zjb _ hp, ZiL k R s R le_rfl (m : ℤ) (by positivity)]
  simp only [Nat.sub_self, rd, Finset.range_zero, Finset.prod_empty, mul_one, Int.toNat_natCast,
    PowerSeries.coeff_X_pow]
  by_cases h : m = k + R
  · simp only [if_pos h, if_pos h.symm, mul_one]
  · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]
theorem Zjd (s R m k : ℕ) (p : Polynomial Zas)
    (hm : m < k + R) : Zja s R m (Polynomial.X ^ k * newton s R * p) = 0 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [show Polynomial.X ^ k * newton s R * (Polynomial.C (p.coeff i) * Polynomial.X ^ i) =
      Polynomial.C (p.coeff i) * (Polynomial.X ^ (k + i) * newton s R) by rw [pow_add]; ring,
    ← Polynomial.smul_eq_C_mul, map_smul, Zjc, if_neg (by omega), smul_zero]
theorem Zje (s R m j a : ℕ) (ha : R < a) (hm : m < j + 1 + R) :
    Zja s R m (Polynomial.X ^ j * ZbR s a) = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = R + b + 1 := ⟨a - R - 1, by omega⟩
  rw [Zcq]
  let Q : Polynomial Zas := ∏ l ∈ Finset.range b,
    (1 - Polynomial.C (qInt s (R + l : ℕ)) * Polynomial.X)
  have hQ : newton s (R + b) = newton s R * Q := by
    simp only [newton, Q, Finset.prod_range_add]
  rw [hQ, show Polynomial.X ^ j *
      -(Polynomial.C (qInt s (R + b : ℕ)) * Polynomial.X * (newton s R * Q)) =
      Polynomial.X ^ (j + 1) * newton s R * (-Polynomial.C (qInt s (R + b : ℕ)) * Q) by
        rw [pow_succ]; ring]
  exact Zjd _ _ _ _ _ hm
theorem Zjf {H d s : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (g : State H d) :
    Matrix.vecMul (ZiY F) (ZbS s) g =
      qInt s (-(H : ℤ) * d.choose 2) * (F * (phi s g).transpose).det := by
  rw [Matrix.vecMul_apply_eq_sum, ZaQ, Finset.mul_sum]
  symm
  let e := Equiv.ofBijective (@Zbe H d) Zbi
  refine Finset.sum_bij (fun f hf => e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
  · simp
  · intro a ha b hb he
    exact congrArg Subtype.val (e.symm.injective he)
  · intro h _
    exact ⟨(Zbe h).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Zbe h).prop⟩,
      e.symm_apply_apply h⟩
  · intro f hf
    have he : (Zbe (e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩)).val = f :=
      congrArg Subtype.val (e.apply_symm_apply ⟨f, (Finset.mem_filter.mp hf).2⟩)
    rw [show ((phi s g).transpose.submatrix f id) =
      ((phi s g).submatrix id f).transpose by rfl, Matrix.det_transpose, ZiY, ZbS, he]
    ring
theorem Zjg {H d : ℕ} (h : State H d) (R c : ℕ) (j : Fin d) :
    ((ZiW h R c).val j).val = (h.val j).val + if j.val < R then c else 0 := by
  simp [ZiW, ZaT, dif_pos j.isLt]
theorem Zjh {H d : ℕ} (R c : ℕ) :
    Function.Injective (fun h : State H d => ZiW h R c) := by
  intro h g he
  apply ZaS
  intro j
  have hh := congrArg (fun h : State (H + c) d => (h.val j).val) he
  simpa only [Zjg, Nat.add_right_cancel_iff] using hh
theorem Zji {H d R c : ℕ} (hR : R ≤ d) (h : State H d)
    (hh : ∀ j : Fin d, j.val < R → (h.val j).val = H) (i : Fin (H + c)) :
    parts (ZiW h R c) i = if hi : c ≤ i.val then parts h ⟨i.val - c, by have := i.isLt; omega⟩ else R := by
  have hi := i.isLt
  unfold parts
  split_ifs with hci
  · apply Zbc (d := d) (ZaZ _ _) (ZaZ _ _)
    intro j
    rw [Zbd, Zbd, Zjg]
    have hz : i.rev.val = (⟨i.val - c, by omega⟩ : Fin H).rev.val := by
      rw [Fin.val_rev, Fin.val_rev]
      change H + c - (i.val + 1) = H - (i.val - c + 1)
      omega
    rw [hz]
    by_cases hj : j.val < R
    · rw [if_pos hj, hh j hj]
      exact iff_of_true (by have := (⟨i.val - c, by omega⟩ : Fin H).rev.isLt; omega)
        (⟨i.val - c, by omega⟩ : Fin H).rev.isLt
    · simp [hj]
  · apply Zbc (d := d) (ZaZ _ _) hR
    intro j
    rw [Zbd, Zjg]
    by_cases hj : j.val < R
    · rw [if_pos hj, hh j hj]
      exact iff_of_true i.rev.isLt hj
    · rw [if_neg hj, Nat.add_zero]
      have hrev : H ≤ i.rev.val := by rw [Fin.val_rev]; omega
      have hj' := (h.val j).isLt
      exact iff_of_false (by omega) hj
theorem Zjj {H d R c : ℕ} (g : State (H + c) d)
    (hg : ∀ i : Fin (H + c), R ≤ parts g i)
    (hg' : ∀ i : Fin (H + c), i.val < c → parts g i = R) :
    ∃ h : State H d, (∀ j : Fin d, j.val < R → (h.val j).val = H) ∧ ZiW h R c = g := by
  have h₁ (j : Fin d) (hj : j.val < R) : (g.val j).val = H + c := by
    apply Zbc (d := H + c) (by have := (g.val j).isLt; omega) le_rfl
    intro i
    have h := hg i.rev
    change R ≤ ZaY g i.rev.rev at h
    rw [Fin.rev_rev] at h
    exact iff_of_true ((Zbd g i j).mp (hj.trans_le h)) i.isLt
  have h₂ (j : Fin d) (hj : R ≤ j.val) : (g.val j).val ≤ H := by
    by_contra! hh
    let i : Fin (H + c) := ⟨H, by have := (g.val j).isLt; omega⟩
    have hi : i.rev.val < c := by
      change H + c - (H + 1) < c
      have := i.isLt
      change H < H + c at this
      omega
    have hc := hg' i.rev hi
    change ZaY g i.rev.rev = R at hc
    rw [Fin.rev_rev] at hc
    have h := (Zbd g i j).mpr hh
    omega
  let h : State H d := ⟨fun j => ⟨min H (g.val j).val, by omega⟩,
    fun i j hij => min_le_min_left H (g.prop hij)⟩
  refine ⟨h, fun j hj => by change min H (g.val j).val = H; rw [h₁ j hj]; omega, ?_⟩
  apply ZaS
  intro j
  rw [Zjg]
  change min H (g.val j).val + (if j.val < R then c else 0) = _
  by_cases hj : j.val < R
  · rw [if_pos hj, h₁ j hj]; omega
  · rw [if_neg hj, add_zero, min_eq_right (h₂ j (Nat.le_of_not_gt hj))]
theorem Zjk {N s R m : ℕ} (i : Fin N) (hi : i.val < m) :
    rowU s (R : ℤ) (m : ℤ) i = 0 := by
  rw [ZiA, rg, PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt hi)]
theorem Zjl {N s R m : ℕ} (i : Fin N) (hi : i.val = m) :
    rowU s (R : ℤ) (m : ℤ) i = 1 := by
  rw [ZiA, rg, hi, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, rk, if_neg (by omega),
    PowerSeries.constantCoeff_invOfUnit]
  rfl
theorem Zjm {H d s R c : ℕ} {F : Matrix (Fin H) (Fin (H + d)) Zas}
    (hF : ∀ i j, j.val < R → F i j = 0)
    (i : Fin (H + c)) (j : Fin (H + c + d)) (hj : j.val < R) : ZiZ F s R c i j = 0 := by
  unfold ZiZ
  split_ifs with hi hc
  · exact Zjk j (by omega)
  · exact hF _ _ (by dsimp; omega)
  · rfl
theorem Zjn {H d s R c : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (g : State (H + c) d) (i j : Fin (H + c)) (hi : i.val < c) :
    (ZiZ F s R c * (phi s g).transpose) i j =
      Zja s R (R + i.val) (Polynomial.X ^ j.val * ZbR s (parts g j)) := by
  let p : Polynomial Zas := Polynomial.X ^ j.val * ZbR s (parts g j)
  have hp : p.degree < ((H + c + d : ℕ) : WithBot ℕ) := by
    apply Polynomial.degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    apply Polynomial.natDegree_mul_le.trans_lt
    rw [Polynomial.natDegree_X_pow]
    have := j.isLt
    have := ZcL g j
    have := Zcn s (parts g j)
    change j.val + (ZbR s (parts g j)).natDegree < H + c + d
    omega
  rw [Zjb _ hp, Matrix.mul_apply]
  simp only [ZiZ, dif_pos hi, Matrix.transpose_apply]
  rfl
theorem Zjo {H d s R c : ℕ} {F : Matrix (Fin H) (Fin (H + d)) Zas}
    (hF : ∀ i j, j.val < R → F i j = 0) (g : State (H + c) d)
    (hb : ¬(∀ i, R ≤ parts g i) ∨ ¬(∀ i : Fin (H + c), i.val < c → parts g i ≤ R)) :
    (ZiZ F s R c * (phi s g).transpose).det = 0 := by
  let M := ZiZ F s R c * (phi s g).transpose
  rcases hb with h | h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    let j : Fin (H + c) := ⟨0, by have := i.isLt; omega⟩
    have hlow : parts g j < R := (ZcK g (show j ≤ i from Nat.zero_le i.val)).trans_lt hi
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < R
    · rw [Zjm hF i k hk, zero_mul]
    · rw [Matrix.transpose_apply, Zdt g j k (by change parts g j + 0 < k.val; omega),
        mul_zero]
  · push Not at h
    obtain ⟨j, hj, hR⟩ := h
    have hc : 0 < c := by omega
    have hn : c ≤ H + c := by omega
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    have hex : ∃ k : Fin (H + c), c - 1 ≤ k.val ∧ (σ k).val < c := by
      by_contra! hh
      let f (i : Fin c) : Fin (c - 1) :=
        ⟨(σ.symm (Fin.castLE hn i)).val, by
          apply Nat.lt_of_not_ge
          intro hi
          have h' := hh _ hi
          rw [Equiv.apply_symm_apply] at h'
          exact (not_le_of_gt i.isLt) h'⟩
      have hfin := Fintype.card_le_of_injective f (fun i j he => by
        have h' : Fin.castLE hn i = Fin.castLE hn j :=
          σ.symm.injective (Fin.ext (congrArg (fun k : Fin (c - 1) => k.val) he))
        exact Fin.ext (congrArg (fun k : Fin (H + c) => k.val) h'))
      simp only [Fintype.card_fin] at hfin
      omega
    obtain ⟨k, hk, hi⟩ := hex
    have hg : R < parts g k := hR.trans_le (ZcK g (by show j.val ≤ k.val; omega))
    have hz : M (σ k) k = 0 := by
      rw [show M (σ k) k = _ from Zjn F g (σ k) k hi,
        Zje s R (R + (σ k).val) k.val (parts g k) hg (by omega)]
    rw [Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ k) hz, mul_zero]
theorem Zjp {H d s R c : ℕ} {F : Matrix (Fin H) (Fin (H + d)) Zas}
    (hR : R ≤ d) (hF : ∀ i j, j.val < R → F i j = 0) (h : State H d)
    (hh : ∀ i : Fin d, i.val < R → (h.val i).val = H) :
    (ZiZ F s R c * (phi s (ZiW h R c)).transpose).det =
      ((-1 : Zas) ^ (c * R) * qInt s ((c : ℤ) * R.choose 2)) * (F * (phi s h).transpose).det := by
  let g := ZiW h R c
  let K := ZiZ F s R c * (phi s g).transpose
  let L := F * (phi s h).transpose
  let e : Fin c ⊕ Fin H ≃ Fin (H + c) := finSumFinEquiv.trans (finCongr (Nat.add_comm c H))
  let f : Fin c ⊕ Fin (H + d) ≃ Fin (H + c + d) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let l (i : Fin c) := e (Sum.inl i)
  let r (i : Fin H) := e (Sum.inr i)
  have hl (i : Fin c) : (l i).val = i.val := rfl
  have hr (i : Fin H) : (r i).val = c + i.val := rfl
  have hfl (i : Fin c) : (f (Sum.inl i)).val = i.val := rfl
  have hfr (i : Fin (H + d)) : (f (Sum.inr i)).val = c + i.val := rfl
  have hleft (j : Fin c) : parts g (l j) = R := by
    rw [Zji hR h hh, dif_neg (by rw [hl]; exact Nat.not_le_of_lt j.isLt)]
  have hright (j : Fin H) : parts g (r j) = parts h j := by
    rw [Zji hR h hh, dif_pos (by rw [hr]; omega)]
    congr 1
    apply Fin.ext
    change (r j).val - c = j.val
    rw [hr]
    omega
  have hsmall (j : Fin c) (k : Fin (H + c + d)) (hk : R + j.val < k.val) :
      phi s g (l j) k = 0 := by
    apply Zdt
    change parts g (l j) + (l j).val < k.val
    rw [hleft, hl]
    exact hk
  have hshift (i : Fin H) (j : Fin (H + d)) :
      phi s g (r i) (f (Sum.inr j)) = phi s h i j := by
    unfold phi
    change ((Polynomial.X : Polynomial Zas) ^ (r i).val * ZbR s (parts g (r i))).coeff
      (f (Sum.inr j)).val = _
    rw [hright, hr, hfr, pow_add, mul_assoc, Nat.add_comm c j.val, Polynomial.coeff_X_pow_mul]
    rfl
  have hFst (i : Fin H) (j : Fin c) : ZiZ F s R c (r i) (f (Sum.inl j)) = 0 := by
    unfold ZiZ
    rw [dif_neg (by rw [hr]; omega), dif_neg (by rw [hfl]; exact Nat.not_le_of_lt j.isLt)]
  have hFsh (i : Fin H) (j : Fin (H + d)) : ZiZ F s R c (r i) (f (Sum.inr j)) = F i j := by
    unfold ZiZ
    rw [dif_neg (by rw [hr]; omega), dif_pos (by rw [hfr]; omega)]
    congr 2 <;> simp [hr, hfr]
  have h21 (i : Fin H) (j : Fin c) : K (r i) (l j) = 0 := by
    simp only [K, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < R + c
    · have hi : ¬(r i).val < c := by rw [hr]; omega
      unfold ZiZ
      rw [dif_neg hi]
      split_ifs with h
      · rw [hF _ _ (by dsimp; omega), zero_mul]
      · rw [zero_mul]
    · rw [hsmall j k (by have := j.isLt; omega), mul_zero]
  have h22 (i j : Fin H) : K (r i) (r j) = L i j := by
    simp only [K, L, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Equiv.sum_comp f, Fintype.sum_sum_type]
    simp only [Function.comp_apply, hFst, zero_mul, Finset.sum_const_zero, zero_add, hFsh, hshift]
  let A := K.submatrix l l
  let B := K.submatrix l r
  have htri : A.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    change K (l i) (l j) = 0
    simp only [K, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val < R + i.val
    · rw [ZiZ, dif_pos (by rw [hl]; exact i.isLt), Zjk k (by rwa [hl]), zero_mul]
    · rw [hsmall j k (by change j.val < i.val at hij; omega), mul_zero]
  have hdiag (i : Fin c) : A i i = (-1 : Zas) ^ R * qInt s (R.choose 2 : ℤ) := by
    let p : Fin (H + c + d) := ⟨R + i.val, by have := i.isLt; omega⟩
    change K (l i) (l i) = _
    simp only [K, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single p]
    · rw [ZiZ, dif_pos (by rw [hl]; exact i.isLt), Zjl p (by rw [hl]), one_mul]
      unfold phi
      change ((Polynomial.X : Polynomial Zas) ^ (l i).val * ZbR s (parts g (l i))).coeff p.val = _
      rw [hleft, hl, show p.val = R + i.val from rfl, Polynomial.coeff_X_pow_mul, Zco]
    · intro k _ hk
      rcases lt_or_gt_of_ne (fun he : k.val = p.val => hk (Fin.ext he)) with hv | hv
      · rw [ZiZ, dif_pos (by rw [hl]; exact i.isLt), Zjk k (by rwa [hl]), zero_mul]
      · rw [hsmall i k hv, mul_zero]
    · simp
  have he : K.submatrix e e = Matrix.fromBlocks A B 0 L := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j
    · rfl
    · rfl
    · exact h21 _ _
    · exact h22 _ _
  change K.det = _
  rw [← Matrix.det_submatrix_equiv_self e, he, Matrix.det_fromBlocks_zero₂₁,
    A.det_of_isUpperTriangular htri]
  simp_rw [hdiag]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, Zax]
  dsimp only [L]
  ring
theorem Zjq {H d s : ℕ} (hs : 0 < s) (R c : ℕ) (hR : R ≤ d)
    (β : State H d → Zas) (F : Matrix (Fin H) (Fin (H + d)) Zas) (γ : Zas)
    (hb : ∀ h, β h ≠ 0 → ∀ j : Fin d, j.val < R → ZaT h j.val = H)
    (hF : ∀ (i : Fin H) (j : Fin (H + d)), j.val < R → F i j = 0)
    (hβ : Matrix.vecMul β (ZbS (H := H) (d := d) s)⁻¹ = γ • ZiY F) :
    Matrix.vecMul (ZiX β R c) (ZbS (H := H + c) (d := d) s)⁻¹ =
      (γ * ((-1 : Zas) ^ (c * R)) * qInt s ((c : ℤ) * ((d.choose 2 : ℤ) - R.choose 2))) •
        ZiY (ZiZ F s R c) := by
  let B := ZbS (H := H) (d := d) s
  let C := ZbS (H := H + c) (d := d) s
  let a := (-1 : Zas) ^ (c * R)
  let p := (c : ℤ) * ((d.choose 2 : ℤ) - R.choose 2)
  let G := ZiZ F s R c
  have hB : IsUnit B.det := Zdy hs
  have hC : IsUnit C.det := Zdy hs
  have hp := congrArg (fun v => Matrix.vecMul v B) hβ
  change Matrix.vecMul (Matrix.vecMul β B⁻¹) B = Matrix.vecMul (γ • ZiY F) B at hp
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul B hB, Matrix.vecMul_one, Matrix.smul_vecMul] at hp
  have hold (h : State H d) : β h =
      γ * (qInt s (-(H : ℤ) * d.choose 2) * (F * (phi s h).transpose).det) := by
    simpa only [Pi.smul_apply, smul_eq_mul, B, Zjf] using congrFun hp h
  have hnew : ZiX β R c = (γ * a * qInt s p) • Matrix.vecMul (ZiY G) C := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, G, C, Zjf]
    by_cases hg : (∀ i, R ≤ parts g i) ∧ (∀ i : Fin (H + c), i.val < c → parts g i ≤ R)
    · obtain ⟨h, hh, he⟩ := Zjj g hg.1 (fun i hi => (hg.2 i hi).antisymm (hg.1 i))
      subst g
      unfold ZiX
      rw [Finset.sum_eq_single h]
      · rw [if_pos rfl, hold, Zjp hR hF h hh]
        have ht : a * a = 1 := by simp [a, ← mul_pow]
        have hq : qInt s p * qInt s (-(H + c : ℤ) * d.choose 2) *
            qInt s ((c : ℤ) * R.choose 2) = qInt s (-(H : ℤ) * d.choose 2) := by
          rw [← Zau, ← Zau]
          congr 1
          dsimp [p]
          ring
        calc
          _ = γ * (a * a) * (qInt s p * qInt s (-(H + c : ℤ) * d.choose 2) *
              qInt s ((c : ℤ) * R.choose 2)) * (F * (phi s h).transpose).det := by rw [ht, hq]; ring
          _ = _ := by dsimp [a]; ring
      · intro k _ hk
        exact if_neg (fun he => hk (Zjh R c he))
      · simp
    · rw [Zjo hF g (not_and_or.mp hg), mul_zero, mul_zero]
      unfold ZiX
      apply Finset.sum_eq_zero
      intro h _
      by_cases he : ZiW h R c = g
      · rw [if_pos he]
        by_contra! hz
        have hh (j : Fin d) (hj : j.val < R) : (h.val j).val = H := by
          simpa only [ZaT, dif_pos j.isLt] using hb h hz j hj
        apply hg
        rw [← he]
        refine ⟨?_, ?_⟩
        · intro i
          rw [Zji hR h hh]
          split_ifs with hi
          · by_contra! hbad
            let j : Fin d := ⟨parts h ⟨i.val - c, by have := i.isLt; omega⟩, by omega⟩
            have hj : j.val < R := hbad
            have hx := (Zbd h (⟨i.val - c, by have := i.isLt; omega⟩ : Fin H).rev j).mpr
              (by rw [hh j hj]; exact Fin.isLt _)
            exact (lt_irrefl _) hx
          · exact le_rfl
        · intro i hi
          rw [Zji hR h hh, dif_neg (not_le_of_gt hi)]
      · exact if_neg he
  change Matrix.vecMul (ZiX β R c) C⁻¹ = (γ * a * qInt s p) • ZiY G
  rw [hnew, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv C hC, Matrix.vecMul_one]
theorem Zjr {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (s : ℕ) (y : Zas) :
    Matrix.vecMul (ZiY F) (gauge s y) =
      (((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ))) •
        ZiY (F * ZbY H d s y) := by
  funext h
  rw [Matrix.vecMul_apply_eq_sum]
  change (∑ g : State H d, ZiY F g *
      (((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ)) * ZbZ (ZbY H d s y) g h)) = _
  have he : F * ZbY H d s y = F * (ZbY H d s y).transpose.transpose := by rw [Matrix.transpose_transpose]
  simp only [Pi.smul_apply, smul_eq_mul, ZiY]
  rw [he, Zcy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have hc : ZbZ (ZbY H d s y) g h = ZbZ (ZbY H d s y).transpose h g := by
    unfold ZbZ
    rw [show (ZbY H d s y).transpose.submatrix (Zbe h).val (Zbe g).val =
        ((ZbY H d s y).submatrix (Zbe g).val (Zbe h).val).transpose from rfl,
      Matrix.det_transpose]
  rw [hc]
  ring
theorem Zjs {H d s : ℕ} (hs : 0 < s) (y γ : Zas)
    (β : State H d → Zas) (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (hβ : Matrix.vecMul β (ZbS s)⁻¹ = γ • ZiY F) :
    Matrix.vecMul (Matrix.vecMul β (Zbo s y)) (ZbS s)⁻¹ =
      (γ * ((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ))) •
        ZiY (F * ZbY H d s y) := by
  rw [Matrix.vecMul_vecMul, Zdz hs, ← Matrix.vecMul_vecMul, hβ, Matrix.smul_vecMul,
    Zjr, smul_smul, mul_assoc]
theorem Zjt {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (p : Zad d) (hp : p ∉ S) (hc : ∀ i ∈ S, e i ≠ 0 → within p i)
    (hb : ZgE S e H) (a : ℤ) (R : ℕ) (hr : Zag p = a + R - 1) :
    ZgW (insert p S) e a ((ZgV p hp hc).mpr hb) =
      ZiW (ZgW S e a hb) R (e p) := by
  apply ZaS
  intro j
  rw [Zjg]
  change Zgy (insert p S) e (a + j.val) =
    Zgy S e (a + j.val) + if j.val < R then e p else 0
  rw [ZgT S e p hp hc]
  exact congrArg (Zgy S e (a + j.val) + ·) (if_congr (by rw [hr]; omega) rfl rfl)
def Zju {H d : ℕ} (s : ℕ) (S : Finset (Zad d)) (e : Zad d → ℕ)
    (a w : ℤ) (P : Prop) (h : State H d) : Zas :=
  if hP : P ∧ ZgE S e H then
    if ZgW S e a hP.2 = h then qInt s w else 0
  else 0
def Zjv {d : ℕ} {ι : Type} [Fintype ι] (s H : ℕ) (S : Finset (Zad d))
    (a : ℤ) (e : ι → Zad d → ℕ) (w : ι → ℤ) (P : ι → Prop) (h : State H d) : Zas :=
  ∑ x, Zju s S (e x) a (w x) (P x) h
theorem Zjw {H d : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    {a : ℤ} (hb : ZgE S e H) (g : State H d) :
    ZgW S e a hb = g ↔ ∀ j : Fin d, ZaT g j.val = Zgy S e (a + j.val) := by
  constructor
  · rintro rfl
    exact ZgX S e a hb
  · intro he
    apply ZaS
    intro j
    exact (he j).symm.trans (ZaU g j)
theorem Zjx {H d s : ℕ} {ι κ : Type} [Fintype ι]
    (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ) (P : ι → Prop)
    (T : Matrix (State H d) κ Zas) (g : κ) :
    Matrix.vecMul (Zjv s H S a e w P) T g =
      ∑ x, if hx : P x ∧ ZgE S (e x) H then
        qInt s (w x) * T (ZgW S (e x) a hx.2) g else 0 := by
  rw [Matrix.vecMul_apply_eq_sum]
  simp_rw [Zjv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x ∧ ZgE S (e x) H
  · simp only [Zju, dif_pos hx, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp [Zju, hx]
theorem Zjy {H d s : ℕ} {S T : Finset (Zad d)} {e f : Zad d → ℕ}
    (a w : ℤ) (P : Prop) (h : State H d) (he : ∀ b, Zgy S e b = Zgy T f b) :
    Zju s S e a w P h = Zju s T f a w P h := by
  have hh : ZgE S e H ↔ ZgE T f H :=
    ⟨fun h => ZgU fun b => he b ▸ ZgF h b,
     fun h => ZgU fun b => (he b).symm ▸ ZgF h b⟩
  by_cases hs : P ∧ ZgE S e H
  · have ht : P ∧ ZgE T f H := ⟨hs.1, hh.mp hs.2⟩
    simp only [Zju, dif_pos hs, dif_pos ht, Zjw, he]
  · simp [Zju, ← hh, hs]
theorem Zjz {d : ℕ} {S T : Finset (Zad d)} (hS : S ⊆ T)
    (e : Zad d → ℕ) (he : ∀ i ∈ T, i ∉ S → e i = 0) (b : ℤ) :
    Zgy T e b = Zgy S e b := by
  apply le_antisymm
  · apply Finset.sup_le
    intro C hC
    obtain ⟨hCT, hn, hr⟩ := (Zgx T b C).mp hC
    let A := C ∩ S
    have hAC : A ⊆ C := Finset.inter_subset_left
    have hA : A ∈ Zgw S b := (Zgx S b A).mpr
      ⟨Finset.inter_subset_right, fun i hi j hj => hn i (hAC hi) j (hAC hj), fun i hi => hr i (hAC hi)⟩
    rw [← Finset.sum_subset hAC (fun i hi hni => he i (hCT hi) fun hs => hni (Finset.mem_inter.mpr ⟨hi, hs⟩))]
    exact Finset.le_sup (f := fun C => ∑ i ∈ C, e i) hA
  · apply Finset.sup_le
    intro C hC
    obtain ⟨hCS, hn, hr⟩ := (Zgx S b C).mp hC
    exact Finset.le_sup (f := fun C => ∑ i ∈ C, e i) ((Zgx T b C).mpr ⟨hCS.trans hS, hn, hr⟩)
theorem ZjA {H d : ℕ} {ι : Type} [Fintype ι] (s : ℕ)
    (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ) (P : ι → Prop)
    (p : Zad d) (hp : p ∉ S) (R c : ℕ) (hr : Zag p = a + R - 1)
    (hc : ∀ x, P x → e x p = c ∧ ∀ i ∈ S, e x i ≠ 0 → within p i) :
    ZiX (Zjv s H S a e w P) R c = Zjv s (H + c) (insert p S) a e w P := by
  let v := Zjv s H S a e w P
  let T : Matrix (State H d) (State (H + c) d) Zas :=
    fun h g => if ZiW h R c = g then 1 else 0
  funext g
  have hT : ZiX v R c g = Matrix.vecMul v T g := by
    rw [Matrix.vecMul_apply_eq_sum]
    simp only [ZiX, T, mul_ite, mul_one, mul_zero]
  change ZiX v R c g = _
  rw [hT, Zjx]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x
  · obtain ⟨he, h⟩ := hc x hx
    subst c
    have hB := ZgV (H := H) p hp h
    by_cases hs : ZgE S (e x) H
    · have ht := hB.mpr hs
      simp only [Zju, dif_pos (And.intro hx hs), dif_pos (And.intro hx ht), T,
        Zjt p hp h hs a R hr, mul_ite, mul_one, mul_zero]
    · have ht := mt hB.mp hs
      simp [Zju, hx, hs, ht]
  · simp [Zju, hx]
theorem ZjB {H d s : ℕ} {ι : Type} [Fintype ι]
    (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ) (P : ι → Prop)
    (h : State H d) (hh : Zjv s H S a e w P h ≠ 0) :
    ∃ x, P x ∧ ∃ hb : ZgE S (e x) H, ZgW S (e x) a hb = h := by
  by_contra! hn
  apply hh
  apply Finset.sum_eq_zero
  intro x _
  unfold Zju
  split_ifs with ht he
  · exact (hn x ht.1 ht.2 he).elim
  · rfl
  · rfl
theorem ZjC {H K d s : ℕ} {ι : Type} [Fintype ι]
    (hK : H ≤ K) (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ)
    (P : ι → Prop) (hold : ∀ i ∈ S, i.1 < a) (l : ℕ)
    (hsat : ∀ x, P x → ∀ hb : ZgE S (e x) H,
      ∀ r < l, ZaT (ZgW S (e x) a hb) r = H) :
    Matrix.vecMul (Zjv s H S a e w P) (Zbo s (qInt s (2 * a + 2))) =
      Zjv s H (S ∪ Zgu d a) (a + 1)
        (fun x : ι × Column K d => ZgY a (e x.1) x.2)
        (fun x => w x.1 + ZgL a x.2)
        (fun x => P x.1 ∧ ∀ r : Fin (d + 1), r.val < l → (x.2 r).val = 0) := by
  funext g
  rw [Zjx]
  unfold Zjv
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  by_cases hx : P x ∧ ZgE S (e x) H
  · let h := ZgW S (e x) a hx.2
    rw [dif_pos hx, ZgM hK, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    let S' := S ∪ Zgu d a
    let e' := ZgY a (e x) z
    have hleg : ZgI h g z ↔ ∃ hb : ZgE S' e' H, ZgW S' e' (a + 1) hb = g := by
      rw [Zhf a S (e x) hx.2 hold h g (ZgX S (e x) a hx.2)]
      constructor
      · intro ⟨hb, hg⟩
        exact ⟨hb, (Zjw hb g).mpr (fun r => by simpa [add_right_comm] using hg r)⟩
      · rintro ⟨hb, rfl⟩
        exact ⟨hb, fun r => by simpa [add_right_comm] using ZgX S' e' (a + 1) hb r⟩
    change qInt s (w x) * (if ZgI h g z then qInt s (ZgL a z) else 0) = _
    by_cases hz : ZgI h g z
    · obtain ⟨hb, hg⟩ := hleg.mp hz
      have hc := ZgP l (hsat x hx.1 hx.2) hz
      rw [if_pos hz, Zju, dif_pos ⟨⟨hx.1, hc⟩, hb⟩, if_pos hg, Zau]
    · rw [if_neg hz, mul_zero, Zju]
      split_ifs with hb hg
      · exact (hz (hleg.mpr ⟨hb.2, hg⟩)).elim
      · rfl
      · rfl
  · rw [dif_neg hx]
    symm
    apply Finset.sum_eq_zero
    intro z _
    have hE : ∀ i ∈ S, e x i = ZgY a (e x) z i := fun i hi => by
      simp [ZgY, (hold i hi).ne]
    unfold Zju
    split_ifs with hh
    · exact (hx ⟨hh.1.1, (ZgR S _ _ hE).mpr
        (fun C hC hn => hh.2 C (hC.trans Finset.subset_union_left) hn)⟩).elim
    · rfl
    · rfl
theorem ZjD {H d s : ℕ} {ι : Type} [Fintype ι]
    (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ) (P : ι → Prop)
    (g : State H d) : Zjv s H S a e w P g =
      ∑ x : {x // P x}, Zju s S (e x) a (w x) True g := by
  have he (x : ι) : Zju s S (e x) a (w x) (P x) g =
      if P x then Zju s S (e x) a (w x) True g else 0 := by
    by_cases hx : P x <;> simp [Zju, hx]
  simp_rw [Zjv, he]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _
theorem ZjE {H d s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {S T : Finset (Zad d)} {e : ι → Zad d → ℕ} {f : κ → Zad d → ℕ}
    {a : ℤ} {w : ι → ℤ} {v : κ → ℤ} {P : ι → Prop} {Q : κ → Prop}
    (E : {x // P x} ≃ {y // Q y}) (hw : ∀ x : {x // P x}, w x = v (E x))
    (he : ∀ (x : {x // P x}) b, Zgy S (e x) b = Zgy T (f (E x)) b) :
    Zjv s H S a e w P = Zjv s H T a f v Q := by
  funext g
  rw [ZjD, ZjD]
  exact Fintype.sum_equiv E _ _ fun x => by
    rw [← hw x]
    exact Zjy a (w x) True g (he x)
abbrev ZjF (K d : ℕ) := Zgo d → Fin (K + 1)
def ZjG (d u : ℕ) : Finset (Zad d) :=
  (Zhk d).filter fun i => i.1 < -(u : ℤ)
theorem ZjH {d u : ℕ} (i : Zad d) :
    i ∈ ZjG d u ↔ -((d + 2 : ℕ) : ℤ) ≤ i.1 ∧ i.1 < -(u : ℤ) := by
  simp only [ZjG, Finset.mem_filter, Zhl]
  omega
theorem ZjI {d u : ℕ} (hu : u < d + 2) :
    ZjG d u = ZjG d (u + 1) ∪ Zgu d (-(u : ℤ) - 1) := by
  ext i
  simp only [ZjH, Finset.mem_union, Zgv, Nat.cast_add, Nat.cast_one]
  omega
theorem ZjJ {d : ℕ} (c : Zgo d) :
    (cellOf (Zgp c)).2 = (c.2.val : ℤ) - 2 * c.1.val := by
  unfold Zgp cellOf Zag
  dsimp only
  omega
def ZjK {K d : ℕ} (u : ℕ) (f : ZjF K d) : Prop :=
  Zhs f ∧ ∀ c : Zgo d, c.1.val < u → (f c).val = 0
def negVec {K d : ℕ} (s H u : ℕ) (b : Fin (d + 1) → ℕ) : State H d → Zas :=
  Zjv s H (ZjG d u) (-(u : ℤ)) (@Zhm K d b)
    (fun f => (Zht f : ℤ)) (ZjK u)
theorem ZjL {K d s : ℕ} (b : Fin (d + 1) → ℕ) :
    negVec (K := K) s K 0 b = Zgs s b := by
  have hS : ZjG d 0 = Zhk d := by
    ext i
    simp only [ZjH, Zhl, Nat.cast_zero, neg_zero]
  funext h
  simp only [negVec, Zjv, Zgs, hS, Nat.cast_zero, neg_zero]
  apply Finset.sum_congr rfl
  intro f _
  have hc : ZjK 0 f ↔ Zhs f := by simp [ZjK]
  simp only [Zju, ← Zhq, ← Zhr, hc]
  by_cases hf : Zhs f ∧ ZgE (Zhk d) (Zhm b f) K
  · rw [dif_pos hf]
    have he : ∀ c : Zgo d, (cellOf (Zgp c)).2 ≤ 0 → (f c).val = 0 := hf.1
    simp only [Zjw, zero_add, eq_true he, hf.2, true_and, Zht]
  · rw [dif_neg hf]
    split_ifs with he
    · exact (hf ⟨he.1, he.2.1⟩).elim
    · rfl
def ZjM {K d : ℕ} (i : Fin (d + 2)) (x : ZjF K d × Column K d) : ZjF K d :=
  fun c => if c.1 = i then x.2 c.2 else x.1 c
def ZjN {K d : ℕ} (i : Fin (d + 2)) (f : ZjF K d) : ZjF K d :=
  fun c => if c.1 = i then 0 else f c
def ZjO {K d : ℕ} (i : Fin (d + 2)) :
    {x : ZjF K d × Column K d // ZjK (i.val + 1) x.1 ∧
       ∀ r : Fin (d + 1), r.val < 2 * i.val + 1 → (x.2 r).val = 0} ≃
    {f : ZjF K d // ZjK i.val f} := by
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · intro x
    refine ⟨ZjM i x.val, ⟨?_, ?_⟩⟩
    · intro c hc
      rw [ZjJ] at hc
      by_cases he : c.1 = i
      · rw [ZjM, if_pos he]
        exact x.2.2 c.2 (by have := congrArg Fin.val he; omega)
      · exact (congrArg Fin.val (if_neg he)).trans (x.2.1.1 c (by rwa [ZjJ]))
    · intro c hc
      have he : c.1 ≠ i := fun h => (Nat.ne_of_lt hc) (congrArg Fin.val h)
      rw [ZjM, if_neg he]
      exact x.2.1.2 c (by omega)
  · intro f
    refine ⟨(ZjN i f.val, fun r => f.val (i, r)), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro c hc
      by_cases he : c.1 = i <;> simp [ZjN, he, f.2.1 c hc]
    · intro c hc
      change (ZjN i f.val c).val = 0
      by_cases he : c.1 = i
      · simp [ZjN, he]
      · rw [ZjN, if_neg he]
        exact f.2.2 c (by have hn : c.1.val ≠ i.val := fun h => he (Fin.ext h); omega)
    · intro r hr
      exact f.2.1 (i, r) (by rw [ZjJ]; dsimp; omega)
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · funext c
      change ZjN i (ZjM i x.val) c = x.val.1 c
      by_cases he : c.1 = i
      · simpa [ZjN, he] using (Fin.ext (x.2.1.2 c (by rw [he]; omega))).symm
      · simp [ZjN, ZjM, he]
    · funext r
      change ZjM i x.val (i, r) = x.val.2 r
      simp [ZjM]
  · intro f
    apply Subtype.ext
    funext c
    obtain ⟨j,r⟩ := c
    change ZjM i (ZjN i f.val, fun r => f.val (i, r)) (j, r) = f.val (j, r)
    by_cases he : j = i <;> simp [ZjM, ZjN, he]
theorem ZjP {K d : ℕ} (i : Fin (d + 2)) (x : ZjF K d × Column K d)
    (hx : ZjK (i.val + 1) x.1) (hz : ∀ r : Fin (d + 1), r.val < 2 * i.val + 1 → (x.2 r).val = 0) :
    (Zht (ZjM i x) : ℤ) = (Zht x.1 : ℤ) + ZgL (-(i.val : ℤ) - 1) x.2 := by
  have hw (c : Zgo d) :
      ((cellOf (Zgp c)).2.toNat : ℤ) * ((ZjM i x c).val : ℤ) =
        ((cellOf (Zgp c)).2.toNat : ℤ) * ((x.1 c).val : ℤ) +
          if c.1 = i then ((c.2.val : ℤ) - 2 * i.val) * (x.2 c.2).val else 0 := by
    by_cases hc : c.1 = i
    · have hf := hx.2 c (by rw [hc]; omega)
      simp only [ZjM, hf, Nat.cast_zero, mul_zero, zero_add, ZjJ, hc, if_true]
      by_cases hr : c.2.val < 2 * i.val + 1
      · simp [hz c.2 hr]
      · rw [Int.toNat_of_nonneg (by omega)]
    · simp [ZjM, hc]
  simp only [Zht, Nat.cast_sum, Nat.cast_mul, hw, Finset.sum_add_distrib, ZgL]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro r _
  ring
def negMid {K d : ℕ} (s H u : ℕ) (b : Fin (d + 1) → ℕ) (p : Zad d) :
    State H d → Zas :=
  Zjv s H ((ZjG d u).erase p) (-(u : ℤ)) (@Zhm K d b)
    (fun f => (Zht f : ℤ)) (ZjK u)
theorem ZjQ {H K d s v : ℕ} (hK : H ≤ K) (hv : v < d + 2)
    (b : Fin (d + 1) → ℕ) (p : Zad d) (hp : p.1 = -(v : ℤ) - 1) (hn : (cellOf p).2 ≤ 0)
    (hz : ∀ c : Zgo d, c.1.val = v → Zgp c ≠ p →
      -1 ≤ (cellOf (Zgp c)).2 → (cellOf (Zgp c)).2 ≤ 0 → b c.2 = 0)
    (hsat : ∀ f : ZjF K d, ZjK (v + 1) f →
      ∀ hb : ZgE (ZjG d (v + 1)) (Zhm b f) H,
      ∀ r < 2 * v + 1, ZaT (ZgW _ _ (-((v + 1 : ℕ) : ℤ)) hb) r = H) :
    Matrix.vecMul (negVec (K := K) s H (v + 1) b) (Zbo s (qInt s (-(2 * (v : ℤ))))) =
      negMid (K := K) s H v b p := by
  let i : Fin (d + 2) := ⟨v, hv⟩
  let a : ℤ := -(v : ℤ) - 1
  have ha : -((v + 1 : ℕ) : ℤ) = a := by dsimp [a]; omega
  have hy : -(2 * (v : ℤ)) = 2 * a + 2 := by dsimp [a]; ring
  have hsat' : ∀ f : ZjF K d, ZjK (v + 1) f →
      ∀ hb : ZgE (ZjG d (v + 1)) (Zhm b f) H,
      ∀ r < 2 * v + 1, ZaT (ZgW _ _ a hb) r = H := ha ▸ hsat
  rw [negVec, ha, hy, ZjC hK _ _ _ _ _
    (fun j hj => by rw [← ha]; exact ((ZjH j).mp hj).2) _ hsat', ← ZjI hv]
  rw [show a + 1 = -(v : ℤ) by dsimp [a]; ring, negMid]
  apply ZjE (ZjO i)
  · intro x
    exact (ZjP i x.val x.2.1 x.2.2).symm
  · intro x t
    let e := ZgY a (Zhm b x.val.1) x.val.2
    change Zgy (ZjG d v) e t =
      Zgy ((ZjG d v).erase p) (Zhm b (ZjM i x.val)) t
    have he : ∀ j ∈ ZjG d v, j ∉ (ZjG d v).erase p → e j = 0 := by
      intro j hj hne
      have h : j = p := by by_contra hn; exact hne (Finset.mem_erase.mpr ⟨hn, hj⟩)
      subst j
      dsimp only [e, ZgY]
      rw [if_pos hp]
      apply x.2.2
      change p.2.val < 2 * v + 1
      change p.1 + (p.1 + (p.2.val : ℤ)) + 2 ≤ 0 at hn
      omega
    rw [Zjz (Finset.erase_subset p _) e he]
    apply ZgQ
    intro j hj
    have hm := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hm
    have hne : Zgp c ≠ p := (Finset.mem_erase.mp hj).1
    simp only [e, ZgY, Zhn]
    by_cases hc : c.1 = i
    · have hv' : c.1.val = v := congrArg Fin.val hc
      have hc' : (Zhj d c).1 = a := by change -(c.1.val : ℤ) - 1 = a; simp [a, hv']
      rw [if_pos hc', show (Zhj d c).2 = c.2 from rfl]
      by_cases hl : 0 < (cellOf (Zgp c)).2
      · simp [Zgq, hl, ZjM, hc]
      · have hb : (x.val.2 c.2).val = 0 := x.2.2 c.2 (by
          rw [ZjJ] at hl
          change c.2.val < 2 * v + 1
          omega)
        by_cases hh : -1 ≤ (cellOf (Zgp c)).2
        · simp [Zgq, hl, hh, hz c hv' hne hh (not_lt.mp hl), hb]
        · simp [Zgq, hl, hh, hb]
    · have hc' : (Zhj d c).1 ≠ a := by
        intro he
        apply hc
        apply Fin.ext
        change -(c.1.val : ℤ) - 1 = -(v : ℤ) - 1 at he
        change c.1.val = v
        omega
      simp [hc', Zgq, ZjM, hc]
theorem ZjR {H K d s v R c : ℕ} (b : Fin (d + 1) → ℕ) (p : Zad d)
    (hp : p ∈ ZjG d v) (hr : Zag p = -(v : ℤ) + R - 1)
    (hc : ∀ f : ZjF K d, ZjK v f → Zhm b f p = c ∧
      ∀ i ∈ (ZjG d v).erase p, Zhm b f i ≠ 0 → within p i) :
    ZiX (negMid (K := K) s H v b p) R c = negVec (K := K) s (H + c) v b := by
  unfold negMid negVec
  rw [ZjA s _ _ _ _ _ p (Finset.notMem_erase p _) R c hr hc, Finset.insert_erase hp]
def ZjS {n : ℕ} (k : Fin (n + 1) → ℕ) (u : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < u), k i
def ZjT {n : ℕ} (k : Fin (n + 1) → ℕ) (u : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => u ≤ i.val), k i
theorem ZjU {n : ℕ} (k : Fin (n + 1) → ℕ) (u : ℕ) :
    ZjS k u + ZjT k u = Zaa k := by
  simpa only [ZjS, ZjT, Zaa, not_lt] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => i.val < u) k
theorem ZjV {n : ℕ} (k : Fin (n + 1) → ℕ) (u : Fin (n + 1)) :
    ZjS k (u.val + 1) = ZjS k u.val + k u := by
  let U := Finset.univ.filter fun i : Fin (n + 1) => i.val < u.val
  have h : Finset.univ.filter (fun i : Fin (n + 1) => i.val < u.val + 1) = insert u U := by
    ext i
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [show i = u ↔ i.val = u.val from ⟨congrArg Fin.val, Fin.ext⟩]
    omega
  rw [ZjS, h, Finset.sum_insert (show u ∉ U by simp [U]), add_comm]
  rfl
theorem ZjW {n : ℕ} (k : Fin (n + 1) → ℕ) (u : Fin (n + 1)) :
    ZjT k (u.val + 1) + k u = ZjT k u.val := by
  have h := ZjV k u
  have h₁ := ZjU k u.val
  have h₂ := ZjU k (u.val + 1)
  omega
theorem ZjX {N s : ℕ} (R m : ℤ) (j : Fin N) (hj : (j.val : ℤ) < m) :
    rowU s R m j = 0 := by
  by_cases hR : R = -1
  · simp [rowU, hR, Ziv, ne_of_lt hj, show (j.val : ℤ) ≠ m + 1 by omega]
  · simp [rowU, hR, not_le_of_gt hj]
theorem ZjY {N M s : ℕ} (R m : ℤ) (c : ℕ) (j : Fin M)
    (hj : c ≤ j.val) (hN : j.val - c < N) :
    rowU s R (m + c) j = rowU s R m (⟨j.val - c, hN⟩ : Fin N) := by
  have hc : ((j.val - c : ℕ) : ℤ) = (j.val : ℤ) - c := Int.ofNat_sub hj
  by_cases hR : R = -1
  · have h₁ : (j.val : ℤ) = m + c ↔ (j.val : ℤ) - c = m := by omega
    have h₂ : (j.val : ℤ) = m + c + 1 ↔ (j.val : ℤ) - c = m + 1 := by omega
    simp only [rowU, if_pos hR, Pi.sub_apply, Pi.smul_apply, Ziv, Fin.val_mk, hc, h₁, h₂]
  · have hh : m + c ≤ (j.val : ℤ) ↔ m ≤ (j.val : ℤ) - c := by omega
    have he : (j.val : ℤ) - (m + c) = (j.val : ℤ) - c - m := by ring
    simp only [rowU, if_neg hR, Fin.val_mk, hc, hh, he]
theorem ZjZ {N s : ℕ} (m : ℤ) (j : Fin N) :
    rowU s 0 m j = Ziv m j := by
  have h : PowerSeries.invOfUnit (1 : PowerSeries Zas) 1 = 1 := by
    simpa using PowerSeries.invOfUnit_mul (1 : PowerSeries Zas) 1 (by simp)
  simp only [rowU, Ziv, if_neg (by omega : (0 : ℤ) ≠ -1), Int.toNat_zero, Finset.range_zero,
    Finset.prod_empty, h, PowerSeries.coeff_one]
  split_ifs <;> first | rfl | omega
theorem Zka {H d s : ℕ} (R m : ℤ) (j : Fin (H + d))
    (hj : (j.val : ℤ) < ZiM H d R - m) : ZiS H d s R m j = rowU s R m j := by
  simp [ZiS, Pi.sub_apply, Pi.smul_apply, ZjX _ _ j hj]
theorem Zkb {H d s : ℕ} (R m : ℤ) (c : ℕ) (j : Fin (H + c + d))
    (hj : c ≤ j.val) :
    ZiS (H + c) d s R (m + c) j =
      ZiS H d s R m ⟨j.val - c, by have := j.isLt; omega⟩ := by
  have hC : ZiM (H + c) d R = ZiM H d R + 2 * c := by simp only [ZiM, Nat.cast_add]; ring
  have he : 2 * (m + c) - ZiM (H + c) d R = 2 * m - ZiM H d R := by rw [hC]; ring
  have hR : ZiM (H + c) d R - (m + c) = ZiM H d R - m + c := by rw [hC]; ring
  simp only [ZiS, Pi.sub_apply, Pi.smul_apply, hR,
    ZjY (N := H + d) R _ c j hj (by have := j.isLt; omega),
    rAlpha, he]
theorem Zkc {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (v : Fin H → Zas) :
    ZiY (fun i j => v i * F i j) = (∏ i, v i) • ZiY F := by
  have h : (fun i j => v i * F i j) = Matrix.diagonal v * F := by
    funext i j
    exact (Matrix.diagonal_mul v F i j).symm
  funext g
  simp only [ZiY, Pi.smul_apply, smul_eq_mul]
  rw [h, show (Matrix.diagonal v * F).submatrix id (Zbe g).val =
    Matrix.diagonal v * F.submatrix id (Zbe g).val by ext; simp [Matrix.diagonal_mul],
    Matrix.det_mul, Matrix.det_diagonal]
def scanR (u : ℕ) : ℤ := 2 * (u : ℤ) - 1
def Zkd (u i t : ℕ) : ℤ := (t : ℤ) + i + u - 1
def Zke {H d : ℕ} (s u : ℕ) (tag : ℕ → ℕ) : Matrix (Fin H) (Fin (H + d)) Zas :=
  fun t r => if tag t.val = 0 then Ziv t.val r else
    ZiS H d s (scanR u) (Zkd u (tag t.val) t.val) r
def Zkf (d u i : ℕ) : ℤ := (d.choose 2 : ℤ) - (i - 1).choose 2 - (u : ℤ) * (i - 1 : ℕ) - u.choose 2
def Zkg (d s u i : ℕ) : Zas :=
  (-1 : Zas) ^ (i - 1 + u) * qInt s (Zkf d u i)
def Zkh (H d s u : ℕ) (tag : ℕ → ℕ) : Zas := ∏ t : Fin H, Zkg d s u (tag t.val)
theorem Zki (d s v i : ℕ) (hi : 0 < i) :
    Zkg d s (v + 1) i * ((-1 : Zas) * qInt s ((i : ℤ) + v - 1)) = Zkg d s v i := by
  have hc : ((v + 1).choose 2 : ℤ) = (v.choose 2 : ℤ) + v := by simp [ZdN]
  have he : Zkf d (v + 1) i + ((i : ℤ) + v - 1) = Zkf d v i := by
    unfold Zkf
    rw [hc, Nat.cast_add, Nat.cast_one, Int.ofNat_sub (by omega : 1 ≤ i)]
    ring
  unfold Zkg
  rw [show i - 1 + (v + 1) = i - 1 + v + 1 by omega, pow_succ]
  calc
    _ = (-1 : Zas) ^ (i - 1 + v) * (qInt s (Zkf d (v + 1) i) * qInt s ((i : ℤ) + v - 1)) := by ring
    _ = _ := by rw [← Zau, he]
theorem Zkj (d s v : ℕ) :
    Zkg d s v v = (-1 : Zas) ^ (2 * v - 1) *
      qInt s ((d.choose 2 : ℤ) - (2 * v - 1).choose 2) := by
  have h : 2 * v - 1 = v - 1 + v := by omega
  unfold Zkg Zkf
  rw [h, ZdN]
  push_cast
  congr 2
  ring
theorem Zkk {H d s : ℕ} (hs : 0 < s) (v : ℕ) (tag : ℕ → ℕ)
    (hR : 2 * v + 1 ≤ d) (ht : ∀ t < H, v + 1 ≤ tag t ∧ tag t + v ≤ d) :
    Zke (H := H) (d := d) s (v + 1) tag * ZbY H d s (qInt s (-(2 * (v : ℤ)))) =
      fun t r => qInt s (Zkd (v + 1) (tag t.val) t.val - 1) * Zke s v tag t r := by
  apply Matrix.ext
  intro t j
  obtain ⟨hl, hh⟩ := ht t.val t.isLt
  let R := scanR (v + 1)
  let m := Zkd (v + 1) (tag t.val) t.val
  have hRv : 1 ≤ R ∧ R ≤ (d : ℤ) := by dsimp [R, scanR]; omega
  have hm : 0 < m ∧ m < 2 * (H : ℤ) + d + R := by
    dsimp [m, R, Zkd, scanR]
    have := t.isLt
    omega
  have hY : 1 - R = -(2 * (v : ℤ)) := by dsimp [R, scanR]; omega
  have hRa : R - 2 = scanR v := by dsimp [R, scanR]; omega
  have hma : m - 1 = Zkd v (tag t.val) t.val := by dsimp [m, Zkd]; omega
  have h0 : tag t.val ≠ 0 := by omega
  change Matrix.vecMul (fun r => Zke s (v + 1) tag t r) (ZbY H d s (qInt s (-(2 * (v : ℤ))))) j = _
  simp only [Zke, if_neg h0]
  have ht' := congrFun (ZiT hs R m hRv hm) j
  rw [hY, hRa, Pi.smul_apply, smul_eq_mul, hma] at ht'
  change Matrix.vecMul (ZiS H d s R m) _ j =
    qInt s (m - 1) * ZiS H d s (scanR v) (Zkd v (tag t.val) t.val) j
  rw [hma]
  exact ht'
theorem Zkl (H d s v : ℕ) (tag : ℕ → ℕ) (ht : ∀ t < H, 0 < tag t) :
    (Zkh H d s (v + 1) tag * ((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ))) *
      (∏ t : Fin H, qInt s (Zkd (v + 1) (tag t.val) t.val - 1)) = Zkh H d s v tag := by
  let a (t : Fin H) := Zkg d s (v + 1) (tag t.val)
  let b (t : Fin H) := (-1 : Zas) * qInt s (-(t.val : ℤ))
  let f (t : Fin H) := Zkd (v + 1) (tag t.val) t.val - 1
  have hb : (∏ t : Fin H, b t) = (-1 : Zas) ^ H * qInt s (-(H.choose 2 : ℤ)) := by
    dsimp [b]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Zdi, Finset.sum_neg_distrib, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => i),
      Finset.sum_range_id, Nat.choose_two_right]
  calc
    _ = ∏ t : Fin H, (a t * b t) * qInt s (f t) := by
      simp only [Finset.prod_mul_distrib, hb, Zkh, a, f]
      ring
    _ = _ := by
      apply Finset.prod_congr rfl
      intro t _
      have he : -(t.val : ℤ) + f t = (tag t.val : ℤ) + v - 1 := by dsimp [f, Zkd]; push_cast; ring
      calc
        _ = a t * ((-1 : Zas) * (qInt s (-(t.val : ℤ)) * qInt s (f t))) := by dsimp [b]; ring
        _ = _ := by rw [← Zau, he]; exact Zki d s v _ (ht t.val t.isLt)
theorem Zkm {H d s v : ℕ} {tag : ℕ → ℕ}
    (ht : ∀ t < H, v + 1 ≤ tag t ∧ tag t + v ≤ d + 1) (i : Fin H) (j : Fin (H + d))
    (hj : j.val < 2 * v - 1) : Zke (H := H) (d := d) s v tag i j = 0 := by
  obtain ⟨hl, hh⟩ := ht i.val i.isLt
  rw [Zke, if_neg (by omega), Zka, ZjX]
  all_goals
    simp only [Zkd, scanR, ZiM]
    have := i.isLt
    omega
theorem Zkn {H d s v c : ℕ} (tag tag' : ℕ → ℕ)
    (ht : ∀ t < H, v + 1 ≤ tag t ∧ tag t + v ≤ d + 1)
    (hnew : ∀ t < c, tag' t = v) (hold : ∀ t < H, tag' (c + t) = tag t) :
    ZiZ (H := H) (d := d) (Zke s v tag) s (2 * v - 1) c = Zke s v tag' := by
  apply Matrix.ext
  intro i j
  by_cases hi : i.val < c
  · rw [ZiZ, dif_pos hi, Zke, hnew i.val hi]
    by_cases hv : v = 0
    · simp [hv, ZjZ]
    · have hR : ((2 * v - 1 : ℕ) : ℤ) = scanR v := by unfold scanR; omega
      have hm : ((2 * v - 1 + i.val : ℕ) : ℤ) = Zkd v v i.val := by unfold Zkd; omega
      rw [if_neg hv, ← hR, ← hm, Zka]
      simp only [ZiM]
      have := j.isLt
      omega
  · have hi' : i.val - c < H := by have := i.isLt; omega
    obtain ⟨hl, hh⟩ := ht _ hi'
    have he : c + (i.val - c) = i.val := by omega
    have htag : tag' i.val = tag (i.val - c) := by simpa only [he] using hold (i.val - c) hi'
    have hn : tag (i.val - c) ≠ 0 := by omega
    let m := Zkd v (tag (i.val - c)) (i.val - c)
    have hm : Zkd v (tag (i.val - c)) i.val = m + c := by dsimp [m, Zkd]; omega
    rw [ZiZ, dif_neg hi, Zke, htag, if_neg hn, hm]
    by_cases hj : c ≤ j.val
    · rw [dif_pos hj, Zkb _ _ c j hj, Zke, if_neg hn]
    · rw [dif_neg hj]
      symm
      rw [Zka, ZjX]
      all_goals simp only [m, scanR, Zkd, ZiM, Nat.cast_add]; have := i.isLt; omega
theorem Zko {S : Type*} [CommMonoid S] {H c : ℕ} (f : Fin (H + c) → S) :
    (∏ i, f i) = (∏ i : Fin c, f ⟨i.val, by have := i.isLt; omega⟩) *
      ∏ i : Fin H, f ⟨c + i.val, by have := i.isLt; omega⟩ := by
  let E : Fin c ⊕ Fin H ≃ Fin (H + c) := finSumFinEquiv.trans (finCongr (Nat.add_comm c H))
  rw [← Equiv.prod_comp E, Fintype.prod_sum_type]
  rfl
theorem Zkp (H d s v c : ℕ) (tag tag' : ℕ → ℕ)
    (hnew : ∀ t < c, tag' t = v) (hold : ∀ t < H, tag' (c + t) = tag t) :
    Zkh (H + c) d s v tag' = Zkh H d s v tag * (-1 : Zas) ^ (c * (2 * v - 1)) *
      qInt s ((c : ℤ) * ((d.choose 2 : ℤ) - (2 * v - 1).choose 2)) := by
  unfold Zkh
  rw [Zko]
  simp only [hnew _ (Fin.isLt _), hold _ (Fin.isLt _), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Zkj, mul_pow, ← pow_mul, Zax, Nat.mul_comm (2 * v - 1) c]
  ring
theorem Zkq {n : ℕ} (k : Fin (n + 1) → ℕ) : Monotone (ZjS k) := by
  intro u v huv
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_le huv
def Zkr {n : ℕ} (k : Fin (n + 1) → ℕ) (p : Σ i : Fin (n + 1), Fin (k i)) :
    Fin (Zaa k) := ⟨ZjS k p.1.val + p.2.val, by
  have h₁ := ZjV k p.1
  have h₂ := ZjU k (p.1.val + 1)
  have h₃ := p.2.isLt
  omega⟩
theorem Zks {n : ℕ} (k : Fin (n + 1) → ℕ) : Function.Injective (Zkr k) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have h := congrArg Fin.val he
  change ZjS k i.val + a.val = ZjS k j.val + b.val at h
  have hi : i = j := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := Zkq k (show i.val + 1 ≤ j.val by omega)
      rw [ZjV] at hm
      have := a.isLt
      omega
    · have hm := Zkq k (show j.val + 1 ≤ i.val by omega)
      rw [ZjV] at hm
      have := b.isLt
      omega
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (by omega))
def Zkt {n : ℕ} (k : Fin (n + 1) → ℕ) :
    (Σ i : Fin (n + 1), Fin (k i)) ≃ Fin (Zaa k) :=
  Equiv.ofBijective (Zkr k) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Zks k, by
      calc
        Fintype.card (Σ i : Fin (n + 1), Fin (k i)) = ∑ i, k i := by simp only [Fintype.card_sigma, Fintype.card_fin]
        _ = Fintype.card (Fin (Zaa k)) := (Fintype.card_fin _).symm⟩)
def rowTag {n : ℕ} (k : Fin (n + 1) → ℕ) (p : ℕ) : ℕ :=
  if hp : p < Zaa k then ((Zkt k).symm ⟨p, hp⟩).1.val else 0
theorem Zku {n : ℕ} (k : Fin (n + 1) → ℕ) (p : ℕ) (hp : p < Zaa k) :
    rowTag k p ≤ n ∧ ZjS k (rowTag k p) ≤ p ∧ p < ZjS k (rowTag k p + 1) := by
  let z := (Zkt k).symm ⟨p,hp⟩
  have h := congrArg Fin.val ((Zkt k).apply_symm_apply ⟨p,hp⟩)
  change ZjS k z.1.val + z.2.val = p at h
  rw [rowTag, dif_pos hp]
  change z.1.val ≤ n ∧ ZjS k z.1.val ≤ p ∧ p < ZjS k (z.1.val + 1)
  rw [ZjV]
  have h₁ := z.1.isLt
  have h₂ := z.2.isLt
  omega
theorem Zkv {n : ℕ} (k : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (p : ℕ)
    (hl : ZjS k i.val ≤ p) (hh : p < ZjS k i.val + k i) : rowTag k p = i.val := by
  have hp : p < Zaa k := by have := ZjU k (i.val + 1); rw [ZjV] at this; omega
  let j : Fin (k i) := ⟨p - ZjS k i.val, by omega⟩
  have he : Zkt k ⟨i, j⟩ = ⟨p, hp⟩ := by
    apply Fin.ext
    change ZjS k i.val + (p - ZjS k i.val) = p
    omega
  rw [rowTag, dif_pos hp, ← he, Equiv.symm_apply_apply]
abbrev Zkw {n : ℕ} (k : Fin (n + 1) → ℕ) (u t : ℕ) : ℕ := rowTag k (ZjS k u + t)
theorem Zkx {n : ℕ} (k : Fin (n + 1) → ℕ) (u t : ℕ) (ht : t < ZjT k u) :
    u ≤ Zkw k u t ∧ Zkw k u t ≤ n := by
  let p := ZjS k u + t
  have hp : p < Zaa k := by dsimp [p]; have := ZjU k u; omega
  obtain ⟨hu, _, hi⟩ := Zku k p hp
  change u ≤ rowTag k p ∧ rowTag k p ≤ n
  refine ⟨?_, hu⟩
  by_contra! h
  have hm := Zkq k (show rowTag k p + 1 ≤ u by omega)
  have hp' : ZjS k u ≤ p := Nat.le_add_right _ _
  exact (not_lt_of_ge (hm.trans hp')) hi
theorem Zky {n : ℕ} (k : Fin (n + 1) → ℕ) (v : Fin (n + 1)) (t : ℕ) (ht : t < k v) :
    Zkw k v.val t = v.val := Zkv k v _ (by omega) (by omega)
theorem Zkz {n : ℕ} (k : Fin (n + 1) → ℕ) (v : Fin (n + 1)) (t : ℕ) :
    Zkw k v.val (k v + t) = Zkw k (v.val + 1) t := by
  simp only [Zkw, ZjV, add_assoc]
def ZkA {n : ℕ} (kind : Family) (s : ℕ) (k : Fin (n + 1) → ℕ) :
    Matrix (Fin (Zaa k)) (Fin (Zaa k + rowGap kind n)) Zas :=
  fun t r => if t.val < k 0 then Ziv t.val r else
    ∑ i : Fin (n + 1), if 0 < i.val ∧ Zab k i ≤ t.val ∧
        t.val < Zab k i + k i then
      ZiS (Zaa k) (rowGap kind n) s (-1) ((t.val : ℤ) + i.val - 1) r
    else 0
def ZkB {n : ℕ} (d s : ℕ) (k : Fin (n + 1) → ℕ) : Zas :=
  (-1 : Zas) ^ (∑ i : Fin (n + 1), (i.val - 1) * k i) *
    qInt s ((Zaa k : ℤ) * d.choose 2 -
      ∑ i : Fin (n + 1), ((i.val - 1).choose 2 : ℤ) * k i)
def ZkC (kind : Family) (n : ℕ) : Prop :=
  if kind = .typeA then 1 ≤ n else 2 ≤ n
theorem ZkD {n : ℕ} (k : Fin (n + 1) → ℕ) : ZjS k 0 = 0 := by simp [ZjS]
theorem ZkE {n : ℕ} (k : Fin (n + 1) → ℕ) : ZjT k 0 = Zaa k := by
  simp [ZjT, Zaa]
theorem ZkF {n d s : ℕ} (k : Fin (n + 1) → ℕ) :
    Zkh (Zaa k) d s 0 (Zkw k 0) = ZkB d s k := by
  have htag (i : Fin (n + 1)) (j : Fin (k i)) : Zkw k 0 ((Zkt k ⟨i, j⟩).val) = i.val := by
    change rowTag k (ZjS k 0 + (ZjS k i.val + j.val)) = i.val
    rw [ZkD, zero_add]
    exact Zkv k i _ (by omega) (by have := j.isLt; omega)
  have hp (i : Fin (n + 1)) : Zkg d s 0 i.val ^ k i =
      (-1 : Zas) ^ ((i.val - 1) * k i) * qInt s (((d.choose 2 : ℤ) - (i.val - 1).choose 2) * k i) := by
    rw [Zkg, Zkf, show (0 : ℕ).choose 2 = 0 by decide]
    simp only [Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero, mul_pow, ← pow_mul, Zax]
  unfold Zkh
  rw [← Equiv.prod_comp (Zkt k), Fintype.prod_sigma]
  simp only [Function.comp_apply, htag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Zdi, ZkB]
  congr 2
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, Zaa]
  ring
section TypeABoundary
def ZkG {n : ℕ} (i : Fin (n + 1)) : Zgo (rowGap .typeA n) :=
  (⟨i.val, by simp [rowGap]; omega⟩, ⟨2 * i.val - 1, by simp [rowGap]; omega⟩)
abbrev ZkH {n : ℕ} (i : Fin (n + 1)) := Zgp (ZkG i)
theorem ZkI {n : ℕ} (i : Fin (n + 1)) :
    (ZkH i).1 = -(i.val : ℤ) - 1 := rfl
theorem ZkJ {n : ℕ} (i : Fin (n + 1)) :
    Zag (ZkH i) = -(i.val : ℤ) + (2 * i.val - 1 : ℕ) - 1 := by
  change -(i.val : ℤ) - 1 + (2 * i.val - 1 : ℕ) = _
  omega
theorem ZkK {n : ℕ} : Function.Injective (@ZkH n) := by
  intro i j he
  have h := congrArg Prod.fst he
  rw [ZkI, ZkI] at h
  exact Fin.ext (by omega)
theorem ZkL {n u : ℕ} (i : Fin (n + 1)) :
    ZkH i ∈ ZjG (rowGap .typeA n) u ↔ u ≤ i.val := by
  have hd : rowGap .typeA n = 2 * n - 1 := rfl
  rw [ZjH, ZkI]
  omega
theorem ZkM {n : ℕ} (i : Fin (n + 1)) :
    -1 ≤ (cellOf (ZkH i)).2 ∧ (cellOf (ZkH i)).2 ≤ 0 := by
  simp only [cellOf, ZkI, ZkJ]
  omega
theorem ZkN {n K : ℕ} (k : Fin (n + 1) → ℕ)
    (f : ZjF K (rowGap .typeA n)) (i : Fin (n + 1)) :
    Zhm (Zac .typeA k) f (ZkH i) = k i := by
  have h := ZkM i
  change Zhm _ f (Zhj _ (ZkG i)) = _
  rw [Zhn]
  unfold Zgq
  rw [if_neg (not_lt.mpr h.2), if_pos h.1]
  have hr : (ZkG i).2.val = 2 * i.val - 1 := rfl
  rw [Zac]
  split_ifs with h₀ hD hO
  · exact congrArg k (Fin.ext (by simp; omega))
  · cases hD.1
  · exact congrArg k (Fin.ext (by dsimp; omega))
  · omega
theorem ZkO {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    within (ZkH i) (ZkH j) := by
  change i.val ≤ j.val at h
  simp only [within, ZkI, ZkJ]
  omega
theorem ZkP {n K u : ℕ} (k : Fin (n + 1) → ℕ)
    (f : ZjF K (rowGap .typeA n)) (S : Finset (Zad (rowGap .typeA n))) (b : ℤ)
    (hs : ∀ i : Fin (n + 1), u ≤ i.val → ZkH i ∈ S ∧ b ≤ Zag (ZkH i)) :
    ZjT k u ≤ Zgy S (Zhm (Zac .typeA k) f) b := by
  let E : Fin (n + 1) ↪ Zad (rowGap .typeA n) := ⟨ZkH, ZkK⟩
  let C := (Finset.univ.filter fun i : Fin (n + 1) => u ≤ i.val).map E
  have hm (p : Zad (rowGap .typeA n)) (hp : p ∈ C) : p ∈ S ∧ b ≤ Zag p := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    exact hs i (Finset.mem_filter.mp hi).2
  have hc : C ∈ Zgw S b := by
    refine (Zgx S b C).mpr ⟨fun p hp => (hm p hp).1, ?_, fun p hp => (hm p hp).2⟩
    intro p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    exact (le_total i j).imp (ZkO) (ZkO)
  have hh := Finset.le_sup (f := fun A => ∑ p ∈ A, Zhm (Zac .typeA k) f p) hc
  simpa only [C, Finset.sum_map, show ∀ i, E i = ZkH i from fun _ => rfl,
    ZkN, ZjT, Zgy] using hh
abbrev ZkQ {n : ℕ} (s : ℕ) (k : Fin (n + 1) → ℕ) (u : ℕ) :=
  negVec (K := Zaa k) s (ZjT k u) u (Zac .typeA k)
abbrev aMid {n : ℕ} (s H : ℕ) (k : Fin (n + 1) → ℕ) (v : Fin (n + 1)) :=
  negMid (K := Zaa k) s H v.val (Zac .typeA k) (ZkH v)
theorem ZkR {n s : ℕ} (k : Fin (n + 1) → ℕ) (v : Fin (n + 1))
    (hv : v.val < n) :
    Matrix.vecMul (ZkQ s k (v.val + 1)) (Zbo s (qInt s (-(2 * (v.val : ℤ))))) =
      aMid s (ZjT k (v.val + 1)) k v := by
  have hd : rowGap .typeA n = 2 * n - 1 := rfl
  have hk : ZjT k (v.val + 1) ≤ Zaa k := by have := ZjU k (v.val + 1); omega
  apply ZjQ hk (by omega) _ _ (ZkI v) (ZkM v).2
  · intro c hc hne hl hh
    rw [ZjJ] at hl hh
    have h : c.2.val ≠ 2 * v.val - 1 := by
      intro he
      exact hne (congrArg Zgp (Prod.ext (Fin.ext hc) (Fin.ext he)))
    rw [Zac, if_neg (by omega), if_neg (by simp), dif_neg (by omega)]
  · intro f _ hb r hr
    rw [ZaT, dif_pos (by omega)]
    change Zgy _ _ _ = _
    apply le_antisymm (ZgF hb _)
    apply ZkP k
    intro i hi
    refine ⟨(ZkL i).mpr hi, ?_⟩
    rw [ZkJ]
    dsimp only
    omega
theorem ZkS {n H s : ℕ} (k : Fin (n + 1) → ℕ) (v : Fin (n + 1)) :
    ZiX (aMid s H k v) (2 * v.val - 1) (k v) =
      negVec (K := Zaa k) s (H + k v) v.val (Zac .typeA k) := by
  apply ZjR _ _ ((ZkL v).mpr le_rfl) (ZkJ v)
  intro f _
  refine ⟨ZkN k f v, ?_⟩
  intro p hp he
  have hm := Finset.mem_of_mem_erase hp
  have h := ((ZjH p).mp hm).2
  have hl : -1 ≤ (cellOf p).2 := by
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hm).1
    change -1 ≤ (cellOf (Zgp c)).2
    by_contra hn
    rw [Zhn] at he
    simp [Zgq, hn, show ¬ 0 < (cellOf (Zgp c)).2 by omega] at he
  change -1 ≤ p.1 + Zag p + 2 at hl
  rw [within, ZkI, ZkJ]
  unfold Zag at hl ⊢
  omega
theorem ZkT {n s : ℕ} (k : Fin (n + 1) → ℕ) (v : Fin (n + 1))
    (h : State (ZjT k (v.val + 1)) (rowGap .typeA n))
    (hh : aMid s (ZjT k (v.val + 1)) k v h ≠ 0)
    (r : Fin (rowGap .typeA n)) (hr : r.val < 2 * v.val - 1) : ZaT h r.val = ZjT k (v.val + 1) := by
  unfold aMid negMid at hh
  obtain ⟨f, _, hb, rfl⟩ := ZjB _ _ _ _ _ _ hh
  rw [ZgX]
  apply le_antisymm (ZgF hb _)
  apply ZkP k
  intro i hi
  refine ⟨Finset.mem_erase.mpr ⟨fun he => ?_, (ZkL i).mpr (by omega)⟩, ?_⟩
  · have he' := congrArg Fin.val (ZkK he)
    omega
  · rw [ZkJ]
    omega
theorem ZkU {n s : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1) → ℕ)
    (g : State 0 (rowGap .typeA n)) : aMid s 0 k (Fin.last n) g = 1 := by
  let d := rowGap .typeA n
  let S := (ZjG d n).erase (ZkH (Fin.last n))
  let e := @Zhm (Zaa k) d (Zac .typeA k)
  have hd : d = 2 * n - 1 := rfl
  have hb : ZgE S (e 0) 0 := by
    intro C hC _
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hC hp)
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hm).1
    have hc := ((ZjH _).mp hm).2
    change -(c.1.val : ℤ) - 1 < -(n : ℤ) at hc
    have hl : (cellOf (Zgp c)).2 < -1 := by
      rw [ZjJ]
      have hr := c.2.isLt
      by_contra hh
      apply hne
      apply congrArg Zgp
      exact Prod.ext (Fin.ext (show c.1.val = n by omega)) (Fin.ext (show c.2.val = 2 * n - 1 by omega))
    unfold e
    rw [Zhn]
    simp [Zgq, not_le.mpr hl]
  change Zjv s 0 S (-(n : ℤ)) e _ (ZjK n) g = _
  rw [Zjv, Finset.sum_eq_single 0]
  · have hz : ZjK n (0 : ZjF (Zaa k) d) := by simp [ZjK, Zhs]
    have he : ZgW S (e 0) (-(n : ℤ)) hb = g := ZaS fun i => by
      have h := (g.val i).isLt
      have h' := ((ZgW S (e 0) (-(n : ℤ)) hb).val i).isLt
      omega
    unfold Zju
    rw [dif_pos ⟨hz, hb⟩, if_pos he]
    simp [Zht, Zat]
  · intro f _ hf
    apply dif_neg
    intro h
    apply hf
    funext c
    apply Fin.ext
    change (f c).val = 0
    by_cases hc : c.1.val < n
    · exact h.1.2 c hc
    · apply h.1.1
      rw [ZjJ]
      have := c.2.isLt
      omega
  · simp
theorem ZkV {n s : ℕ} (hn : 1 ≤ n) (hs : 0 < s) (k : Fin (n + 1) → ℕ)
    (tag : ℕ → ℕ) :
    Matrix.vecMul (aMid s 0 k (Fin.last n)) (ZbS s)⁻¹ =
      Zkh 0 (rowGap .typeA n) s n tag • ZiY (Zke s n tag) := by
  let F := Zke (H := 0) (d := rowGap .typeA n) s n tag
  have h : aMid s 0 k (Fin.last n) = Matrix.vecMul (ZiY F) (ZbS s) := by
    funext g
    rw [ZkU hn, Zjf]
    simp [Zat]
  rw [h, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (Zdy hs), Matrix.vecMul_one]
  simp [Zkh, F]
theorem ZkW {n s : ℕ} (k : Fin (n + 1) → ℕ) :
    Zke (H := Zaa k) (d := rowGap .typeA n) s 0 (Zkw k 0) = ZkA .typeA s k := by
  apply Matrix.ext
  intro t r
  let z := (Zkt k).symm t
  let i := z.1
  have h := congrArg Fin.val ((Zkt k).apply_symm_apply t)
  change ZjS k i.val + z.2.val = t.val at h
  have hlt : z.2.val < k i := z.2.isLt
  have hl : ZjS k i.val ≤ t.val := by omega
  have hh : t.val < ZjS k i.val + k i := by omega
  have htag := Zkv k i t.val hl hh
  have h0 : t.val < k 0 ↔ i.val = 0 := by
    constructor
    · intro ht
      have he := Zkv k 0 t.val (by simp [ZkD]) (by simpa [ZkD] using ht)
      exact htag.symm.trans he
    · intro hi
      have hi' : i = 0 := Fin.ext hi
      simpa [hi', ZkD] using hh
  rw [Zke, Zkw, ZkD, zero_add, htag, ZkA]
  by_cases hi : i.val = 0
  · rw [if_pos hi, if_pos (h0.mpr hi)]
  · rw [if_neg hi, if_neg (mt h0.mp hi), Finset.sum_eq_single i]
    · rw [if_pos ⟨Nat.pos_of_ne_zero hi, hl, hh⟩]
      simp [scanR, Zkd]
    · intro j _ hji
      apply if_neg
      rintro ⟨_, hjl, hjr⟩
      exact hji (Fin.ext ((Zkv k j t.val hjl hjr).symm.trans htag))
    · simp
def ZkX {n : ℕ} (s : ℕ) (k : Fin (n + 1) → ℕ) (u : ℕ) : Prop :=
  Matrix.vecMul (ZkQ s k u) (ZbS s)⁻¹ =
    Zkh (ZjT k u) (rowGap .typeA n) s u (Zkw k u) • ZiY (Zke s u (Zkw k u))
theorem ZkY {n s : ℕ} (hn : 1 ≤ n) (hs : 0 < s) (k : Fin (n + 1) → ℕ)
    (v : Fin (n + 1)) (ih : v.val < n → ZkX s k (v.val + 1)) :
    ZkX s k v.val := by
  let H := ZjT k (v.val + 1)
  let d := rowGap .typeA n
  let c := k v
  let tag := Zkw k (v.val + 1)
  let tag' := Zkw k v.val
  have hd : d = 2 * n - 1 := rfl
  have ht (t : ℕ) (hh : t < H) : v.val + 1 ≤ tag t ∧ tag t + v.val ≤ d := by
    obtain ⟨h₁, h₂⟩ := Zkx k (v.val + 1) t hh
    exact ⟨h₁, by dsimp [tag]; omega⟩
  have h : Matrix.vecMul (aMid s H k v) (ZbS s)⁻¹ =
      Zkh H d s v.val tag • ZiY (Zke s v.val tag) := by
    by_cases hv : v.val < n
    · have hb := Zjs hs (qInt s (-(2 * (v.val : ℤ))))
        (Zkh H d s (v.val + 1) tag) (ZkQ s k (v.val + 1)) (Zke s (v.val + 1) tag) (ih hv)
      rw [ZkR k v hv, Zkk hs v.val tag (by omega) ht, Zkc,
        smul_smul, Zkl H d s v.val tag (fun t hh => by have := (ht t hh).1; omega)] at hb
      exact hb
    · have hH : H = 0 := by
        by_contra! h
        obtain ⟨h₁,h₂⟩ := Zkx k (v.val + 1) 0 (Nat.pos_of_ne_zero h)
        omega
      rw [hH, show v = Fin.last n from Fin.ext (by simp; omega)]
      exact ZkV hn hs k tag
  have ht' (t : ℕ) (hh : t < H) : v.val + 1 ≤ tag t ∧ tag t + v.val ≤ d + 1 :=
    ⟨(ht t hh).1, (ht t hh).2.trans (Nat.le_succ _)⟩
  have hnew : ∀ t < c, tag' t = v.val := Zky k v
  have hold : ∀ t < H, tag' (c + t) = tag t := fun t _ => Zkz k v t
  have hi := Zjq hs (2 * v.val - 1) c (show 2 * v.val - 1 ≤ d by omega)
    (aMid s H k v) (Zke s v.val tag) (Zkh H d s v.val tag)
    (ZkT k v) (Zkm ht') h
  rw [ZkS k v, ← Zkp H d s v.val c tag tag' hnew hold,
    Zkn tag tag' ht' hnew hold] at hi
  have hL : H + c = ZjT k v.val := ZjW k v
  rw [hL] at hi
  exact hi
theorem ZkZ {n s : ℕ} (hn : 1 ≤ n) (hs : 0 < s) (k : Fin (n + 1) → ℕ) :
    Matrix.vecMul (Zgt .typeA k s) (ZbS s)⁻¹ =
      ZkB (rowGap .typeA n) s k • ZiY (ZkA .typeA s k) := by
  have h (u : ℕ) (hu : u ≤ n) : ZkX s k u := by
    induction hu using Nat.decreasingInduction with
    | self => exact ZkY hn hs k (Fin.last n) (fun h => (lt_irrefl n h).elim)
    | of_succ u hu ih => exact ZkY hn hs k ⟨u, by omega⟩ (fun _ => ih)
  have h₀ := h 0 (Nat.zero_le _)
  unfold ZkX ZkQ at h₀
  rw [ZkE, ZjL, ZkF, ZkW] at h₀
  exact h₀
end TypeABoundary
theorem Zla {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ)
    (hd : 0 < rowGap kind n)
    (hframe : let s := scale (rowGap kind n)
      Matrix.vecMul (Zgt kind k s) (ZbS s)⁻¹ =
        ZkB (rowGap kind n) s k • ZiY (ZkA kind s k)) :
    let d := rowGap kind n
    let s := scale d
    ZaN s (Zaq kind k) =
      ZkB d s k * ZeR d s 2 *
        (stack (ZkA kind s k) (Zee (Zaa k) d s 2 hd (by
          unfold s scale
          omega) (by decide))).det := by
  dsimp only at hframe ⊢
  let d := rowGap kind n
  let s := scale d
  have hs : 0 < s := by unfold s scale; omega
  let F := ZkA kind s k
  let M := Zee (Zaa k) d s 2 hd hs (by decide)
  let β := Zgt kind k s
  let γ := ZkB d s k
  let δ := ZeR d s 2
  change ZaN s (Zaq kind k) = γ * δ * (stack F M).det
  rw [Ziu kind hd k s hs]
  change dotProduct β (tail s 0) = _
  rw [Zgn hd hs, Matrix.dotProduct_mulVec, hframe]
  change dotProduct (γ • ZiY F) (δ • Zfi M) = _
  rw [smul_dotProduct, dotProduct_smul]
  change γ * (δ * (∑ h, (F.submatrix id (Zbe h).val).det * Zfi M h)) = _
  rw [← Zfk F M, mul_assoc]
def Zlb {n : ℕ} (k : Fin (n + 1) → ℕ) (i : Fin n) : ℕ :=
  (∑ j : Fin (n + 1), if i.val < j.val then k j else 0) + (n - i.val)
def Zlc {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ) : ℕ :=
  2 * n + 2 * Zaa k + if kind = .typeA then 1 else 0
def Zld {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ) (i : Fin n) : ℚ :=
  (Zlb k i : ℚ) - if kind = .typeD then 1 / 2 else 0
def Zle {n : ℕ} {S : Type} [CommMonoid S] (f : Fin n → Fin n → S) : S :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), f i j
def Zlf {n : ℕ} (kind : Family) (s : ℕ) (k : Fin (n + 1) → ℕ) : Zas :=
  let m := Zlc kind k
  ZaG s m m ^ n *
    (if kind = .typeA then ∏ i : Fin n, ZaM s (Zlb k i) m else 1) *
    Zle (fun i j => ZaM s (Zlb k i - Zlb k j) m *
      ZaM s (Zlb k i + Zlb k j - if kind = .typeD then 1 else 0) m)
def Zlg (kind : Family) (s n : ℕ) : Zas :=
  if kind = .typeA then ZaG s 1 1 ^ n
  else ZaG s 2 2 * ZaG s 1 1 ^ (n - 1)
def Zlh (d : ℕ) {n : ℕ} (j : Fin n) (r : ℤ) : ℤ :=
  (d : ℤ) * (r * (r - 1) / 2) + j.val * r
theorem Zli (r : ℤ) : 0 ≤ r * (r - 1) / 2 := by
  apply Int.ediv_nonneg _ (by decide)
  by_cases h : r ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)
theorem Zlj {d n : ℕ} (j : Fin n) (hj : j.val ≤ d) (r : ℤ) :
    0 ≤ Zlh d j r := by
  unfold Zlh
  by_cases hr : 0 ≤ r
  · exact add_nonneg (mul_nonneg (by positivity) (Zli r))
      (mul_nonneg (by positivity) hr)
  · have hr' : r ≤ -1 := by omega
    have hc : -r ≤ r * (r - 1) / 2 := by
      apply (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 2)).mpr
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show r ≤ 0 by omega) (show r + 1 ≤ 0 by omega)]
    have hJ : (j.val : ℤ) ≤ d := by exact_mod_cast hj
    calc
      (0 : ℤ) ≤ ((d : ℤ) - j.val) * (-r) := mul_nonneg (sub_nonneg.mpr hJ) (by omega)
      _ = (d : ℤ) * (-r) + j.val * r := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg d)) le_rfl
theorem Zlk {d n : ℕ} (hd : 0 < d) (j : Fin n) (r T : ℤ) :
    (2 * T + 1) * |r| ≤ 2 * Zlh d j r + (T + j.val + 1)^2 + 1 := by
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hq := Zli r
  have hdiv := Int.mul_ediv_add_emod (r * (r - 1)) 2
  have hrem := Int.emod_lt_of_pos (r * (r - 1)) (by decide : (0 : ℤ) < 2)
  have hmod : (r * (r - 1)) % 2 ≤ 1 := by omega
  have hmul : r * (r - 1) / 2 ≤ (d : ℤ) * (r * (r - 1) / 2) :=
    le_mul_of_one_le_left hq hd'
  have hJ : 0 ≤ (j.val : ℤ) * (r + |r|) := mul_nonneg (by positivity) (by linarith [neg_abs_le r])
  have hm := le_abs_self r
  have hs := sq_nonneg (|r| - (T + j.val + 1))
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  unfold Zlh
  nlinarith only [hdiv, hmod, hmul, hm, hJ, hs, hsq]
def Zll (d : ℕ) {n : ℕ} (j : Fin n) (r : ℤ) : ℤ :=
  (d : ℤ) * r + j.val + 1 - n
theorem Zlm {s m d n : ℕ} (hs : 0 < s) (hm : 0 < m) (hd : 0 < d)
    (j : Fin n) (hj : j.val ≤ d) (x : ℚ) :
    ∃ C : ℤ, ∀ r w : ℤ, |w| ≤ (d : ℤ) * |r| + |(j.val : ℤ) + 1 - n| + 1 →
      |r| - C ≤ (s : ℤ) * ((m : ℤ) * Zlh d j r) + ⌊(s : ℚ) * (x * w)⌋ := by
  let A := ⌈|(s : ℚ) * x|⌉
  let B := |(j.val : ℤ) + 1 - n| + 1
  let T := A * d + 1
  let C := (T + j.val + 1)^2 + 1 + A * B
  refine ⟨C, fun r w hw => ?_⟩
  have ha : |(s : ℚ) * x| ≤ (A : ℚ) := Int.le_ceil _
  have hA : (0 : ℚ) ≤ A := (abs_nonneg _).trans ha
  have hw' : |w| ≤ (d : ℤ) * |r| + B := by unfold B; linarith
  have hb : |(w : ℚ)| ≤ (↑((d : ℤ) * |r| + B) : ℚ) := by exact_mod_cast hw'
  have hprod : |((s : ℚ) * x) * w| ≤ (A : ℚ) * (↑((d : ℤ) * |r| + B) : ℚ) := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hA
  have hf : -(A * ((d : ℤ) * |r| + B)) ≤ ⌊(s : ℚ) * (x * w)⌋ := by
    apply Int.le_floor.mpr
    push_cast
    rw [← mul_assoc]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_natCast] using
      (neg_le_neg hprod).trans (neg_abs_le _)
  have hg := Zlk hd j r T
  have hdg := Zlj j hj r
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hscale : Zlh d j r ≤ (s : ℤ) * ((m : ℤ) * Zlh d j r) :=
    (le_mul_of_one_le_left hdg hm').trans (le_mul_of_one_le_left (mul_nonneg (by positivity) hdg) hs')
  change (2 * (A * d + 1) + 1) * |r| ≤
    2 * Zlh d j r + (T + j.val + 1)^2 + 1 at hg
  dsimp only [C]
  nlinarith only [hg, hscale, hf, abs_nonneg r, sq_nonneg (T + j.val + 1)]
def Zln (kind : Family) (r : ℤ) : ℚ :=
  if kind = .typeA ∧ r % 2 = 1 then -1 else 1
def Zlo {n : ℕ} (kind : Family) (s : ℕ) (k : Fin (n + 1) → ℕ) (i j : Fin n)
    (r : ℤ) : Zas :=
  let d := rowGap kind n
  let e := Zll d j r
  let x := Zld kind k i
  HahnSeries.C (Zln kind r) * qInt s ((Zlc kind k : ℤ) * Zlh d j r) *
    (qRat s (x * e) + if kind = .typeA then -qRat s (x * (1 - e : ℤ)) else qRat s (x * (-e)))
theorem Zlp {n s : ℕ} (kind : Family) (hn : ZkC kind n) (hs : 0 < s)
    (k : Fin (n + 1) → ℕ) (i j : Fin n) :
    Set.IsPWO (⋃ r : ℤ, (Zlo kind s k i j r).support) ∧
      ∀ e, {r : ℤ | (Zlo kind s k i j r).coeff e ≠ 0}.Finite := by
  let d := rowGap kind n
  let m := Zlc kind k
  let x := Zld kind k i
  let e := Zll d j
  let e' (r : ℤ) := if kind = .typeA then 1 - e r else -e r
  let E (u : ℤ → ℤ) (r : ℤ) := (s : ℤ) * ((m : ℤ) * Zlh d j r) + ⌊(s : ℚ) * (x * u r)⌋
  have hn' : 0 < n := by cases kind <;> simp [ZkC] at hn <;> omega
  have hd : 0 < d := by cases kind <;> simp [d, rowGap, ZkC] at hn ⊢ <;> omega
  have hm : 0 < m := by unfold m Zlc; omega
  have hj : j.val ≤ d := by
    have := j.isLt
    cases kind <;> simp [d, rowGap, ZkC] at hn ⊢ <;> omega
  obtain ⟨C, hC⟩ := Zlm hs hm hd j hj x
  have he (r : ℤ) : |e r| ≤ (d : ℤ) * |r| + |(j.val : ℤ) + 1 - n| := by
    rw [show e r = (d : ℤ) * r + ((j.val : ℤ) + 1 - n) by dsimp [e, Zll]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)])
  have he' (r : ℤ) : |e' r| ≤ (d : ℤ) * |r| + |(j.val : ℤ) + 1 - n| + 1 := by
    by_cases hk : kind = .typeA
    · simp only [e', if_pos hk]
      have h := abs_add_le (1 : ℤ) (-e r)
      rw [abs_one, abs_neg, ← sub_eq_add_neg] at h
      linarith only [h, he r]
    · simp only [e', if_neg hk, abs_neg]
      linarith [he r]
  have hsplit (r : ℤ) : Zlo kind s k i j r =
      HahnSeries.single (E e r) (Zln kind r) +
        HahnSeries.single (E e' r) (if kind = .typeA then -Zln kind r else Zln kind r) := by
    by_cases hk : kind = .typeA <;>
      simp only [Zlo, qInt, qRat, HahnSeries.C_apply, hk, if_true, if_false, E, e', e, d, m, x,
        mul_add, HahnSeries.single_mul_single, Int.cast_neg, mul_neg, HahnSeries.single_neg, zero_add, mul_one]
  have hlow (r z : ℤ) (hz : (Zlo kind s k i j r).coeff z ≠ 0) : |r| - C ≤ z := by
    by_contra! h
    have h₁ : |r| - C ≤ E e r := hC r (e r) (by linarith [he r])
    have h₂ : |r| - C ≤ E e' r := hC r (e' r) (he' r)
    apply hz
    rw [hsplit, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (ne_of_lt (h.trans_le h₁)),
      HahnSeries.coeff_single_of_ne (ne_of_lt (h.trans_le h₂)), add_zero]
  refine ⟨BddBelow.isWF ⟨-C, ?_⟩ |>.isPWO, ?_⟩
  · intro z hz
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hz
    have h := hlow r z hr
    linarith [abs_nonneg r]
  · intro z
    apply (Set.finite_Icc (-(z + C)) (z + C)).subset
    intro r hr
    exact abs_le.mp (by have h := hlow r z hr; linarith)
def Zlq {n s : ℕ} (kind : Family) (hn : ZkC kind n) (hs : 0 < s)
    (k : Fin (n + 1) → ℕ) : Zas :=
  (∏ i : Fin n, qRat s (Zld kind k i * (n - i.val - 1 : ℕ))) *
    (Matrix.of fun i j : Fin n => Zca (Zlo kind s k i j)
      (Zlp kind hn hs k i j).1 (Zlp kind hn hs k i j).2).det
def Zlr (kind : Family) : Zas := if kind = .typeA then 2 else 4
section TypeAGauss
abbrev Zls (ι : Type*) := HahnSeries.SummableFamily ℤ ℚ ι
theorem Zlt (A B z : ℤ) (hA : 1 ≤ A) :
    |z| - (|B| + 1)^2 ≤ A*z^2 + B*z := by
  have h := neg_abs_le (B*z)
  rw [abs_mul] at h
  have h₁ := mul_nonneg (abs_nonneg z) (show 0 ≤ |B| + 1 by positivity)
  have h₂ := sq_nonneg (|z| - (|B| + 1))
  have h₃ := sq_abs z
  have h₄ := mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg z)
  nlinarith only [h, h₁, h₂, h₃, h₄]
def Zlu {ι : Type*} (A B : ℤ) (hA : 1 ≤ A) (p : ι ↪ ℤ) : Zls ι := by
  let f (i : ι) := qInt 1 (A*(p i)^2 + B*p i)
  let C := (|B| + 1)^2
  have hl {i : ι} {z : ℤ} (hz : (f i).coeff z ≠ 0) : |p i| - C ≤ z := by
    have h := HahnSeries.orderTop_le_of_coeff_ne_zero hz
    change (qInt 1 (A*(p i)^2 + B*p i)).orderTop ≤ z at h
    rw [Zav, Nat.cast_one, one_mul] at h
    exact (Zlt A B (p i) hA).trans (WithTop.coe_le_coe.mp h)
  refine ⟨f, (BddBelow.isWF ⟨-C, ?_⟩).isPWO, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    simpa only [zero_sub] using (sub_le_sub_right (abs_nonneg (p i)) C).trans (hl hi)
  · intro z
    refine ((Set.finite_Icc (-(z + C)) (z + C)).preimage p.injective.injOn).subset ?_
    intro i hi
    exact abs_le.mp (by have h := hl hi; omega)
def Zlv (d b : ℕ) (hd : 0 < d) : ℤ ↪ ℤ where
  toFun := fun l => (b : ℤ) + d*l
  inj' := fun l m h => mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hd) : (d : ℤ) ≠ 0)
    (add_left_cancel h)
def Zlw (d b : ℕ) (hd : 0 < d) : ℕ ↪ ℤ where
  toFun := fun l => Zlv d b hd l
  inj' := fun _ _ h => Int.ofNat_inj.mp ((Zlv d b hd).injective h)
def Zlx (A B : ℤ) (hA : 1 ≤ A) (p : ℕ ↪ ℤ) : Zls ℕ :=
  HahnSeries.SummableFamily.smulFamily (fun l : ℕ => (-1 : ℚ)^l) (Zlu A B hA p)
theorem Zly (A B : ℤ) (hA : 1 ≤ A) (p : ℕ ↪ ℤ) (l : ℕ) :
    Zlx A B hA p l = (-1 : Zas)^l * qInt 1 (A*(p l)^2 + B*p l) := by
  change ((-1 : ℚ)^l) • qInt 1 (A*(p l)^2 + B*p l) = _
  rcases Nat.even_or_odd l with h|h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_mul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_smul, one_smul, neg_one_mul]
def gaussA (d M : ℕ) (h z : ℤ) : Zas :=
  qInt 1 (12*(2*(M : ℤ)+1)*z^2 - 12*(d : ℤ)*h*z) + qInt 1 (12*(2*(M : ℤ)+1)*z^2 + 12*(d : ℤ)*h*z)
def Zlz (d M : ℕ) (h : ℤ) (hM : 0 < M) (p : ℕ ↪ ℤ) : Zls ℕ :=
  Zlx (12*(2*(M : ℤ)+1)) (-(12*(d : ℤ)*h)) (by omega) p +
    Zlx (12*(2*(M : ℤ)+1)) (12*(d : ℤ)*h) (by omega) p
theorem ZlA (d M : ℕ) (h : ℤ) (hM : 0 < M) (p : ℕ ↪ ℤ) (i : ℕ) :
    Zlz d M h hM p i = (-1 : Zas)^i * gaussA d M h (p i) := by
  simp only [Zlz, HahnSeries.SummableFamily.add_apply, Zly, gaussA, neg_mul, ← sub_eq_add_neg, mul_add]
def ZlB (d M b : ℕ) (h : ℤ) (hd : 0 < d) (hM : 0 < M) : Zas :=
  (Zlz d M h hM (Zlw d b hd)).hsum - if b = d then 1 else 0
def ZlC (d M b : ℕ) : Zas :=
  qInt 1 (36*(d : ℤ)*b - 12*(2*(M : ℤ)+1)*(b : ℤ)^2) /
    ((1 - qInt (scale d) b) * (1 - qInt (scale d) (2*(b : ℤ))))
theorem ZlD {s l : ℕ} {a : ℤ} (hs : 0 < s) (ha : 0 < a) :
    Zcb s (a + 1) l / Zcb s a l = (1 - qInt s (a + l)) / (1 - qInt s a) := by
  apply (div_eq_div_iff (Zch hs ha _) (Zaz hs ha)).mpr
  rw [Zcf, mul_comm]
theorem ZlE {H d s a r l : ℕ} (hs : 0 < s) (hd : Odd d) :
    let j := a + d*l
    ZdX H d s 2 a r l =
      (-1 : Zas)^l * qInt s (ZdL H d 2 a l) * (1 - qInt s (j + 1 : ℕ)) *
        (qInt s (-(r : ℤ) * j) - qInt s ((r + 1 : ℤ)*2 + (r + 2 : ℤ)*j)) /
        ((1 - qInt s (a + 1 : ℕ)) * (1 - qInt s (2 + 2*a : ℕ))) := by
  dsimp only
  let b : ℤ := (a + 1 : ℕ)
  let j := a + d*l
  have hb : 0 < b := by dsimp [b]; omega
  have hQ := ZlD (a := b) (l := d*l) hs hb
  have h₁ : b + 1 = ((2 + a : ℕ) : ℤ) := by dsimp [b]; omega
  have h₂ : b + (d*l : ℕ) = (j + 1 : ℕ) := by dsimp [b, j]; omega
  rw [h₁, h₂] at hQ
  rw [ZdX, ZdM, pow_mul, hd.neg_one_pow, hQ,
    ZdG hs (show 0 < 2 by decide)]
  let y := 1 - qInt s (2 + 2*j : ℕ)
  have hy : y ≠ 0 := Zaz hs (by omega)
  have he (x p v u w : Zas) : x*(y/p)*(v/u)*(w/y) = x*v*w/(u*p) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      _ = (y*y⁻¹)*(x*v*w*(p⁻¹*u⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hy, one_mul]
  exact he _ _ _ _ _
theorem ZlF {H d n a l : ℕ} (hd : d + 1 = 2*n) :
    let b := (a : ℤ) + 1
    let z := b + (d : ℤ)*l
    (scale d : ℤ)*ZdL H d 2 a l = 12*(2*(H + n : ℤ)+1)*(z^2 - b^2) - 36*(d : ℤ)*(z - b) := by
  dsimp only
  have hDn : (d : ℤ) = 2*(n : ℤ) - 1 := by omega
  have hc (x : ℕ) : 24*(d : ℤ)*(x.choose 2 : ℤ) = 12*(d : ℤ)*((x : ℤ)*(x - 1)) := by
    rw [← ZdO]
    ring
  simp only [scale, ZdL, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, mul_add, mul_sub, hc]
  rw [hDn]
  ring
theorem ZlG (s : ℕ) (e : ℤ) : qInt s e = qInt 1 ((s : ℤ)*e) := by simp [qInt]
theorem ZlH {u v x y c g₁ g₂ g₃ g₄ : ℤ} (h₁ : u + x = c + g₁) (h₂ : u + v + y = c + g₂)
    (h₃ : u + v + x = c + g₃) (h₄ : u + y = c + g₄) :
    qInt 1 u * (1 - qInt 1 v) * (qInt 1 x - qInt 1 y) =
      qInt 1 c * ((qInt 1 g₁ + qInt 1 g₂) - (qInt 1 g₃ + qInt 1 g₄)) := by
  have e (a b : ℤ) : qInt 1 a * qInt 1 b = qInt 1 (a + b) := (Zau 1 a b).symm
  have h : qInt 1 u * (1 - qInt 1 v) * (qInt 1 x - qInt 1 y) =
      (qInt 1 u * qInt 1 x + qInt 1 u * qInt 1 v * qInt 1 y) -
        (qInt 1 u * qInt 1 v * qInt 1 x + qInt 1 u * qInt 1 y) := by ring
  rw [h]
  simp only [e]
  rw [h₁, h₂, h₃, h₄]
  simp only [Zau]
  ring
theorem ZlI {n : ℕ} (hn : 1 ≤ n) : rowGap .typeA n + 1 = 2*n := by
  simp [rowGap]
  omega
theorem ZlJ {H n a r l : ℕ} (hn : 1 ≤ n) :
    let d := rowGap .typeA n
    let M := H + n
    let z := (a : ℤ) + 1 + (d : ℤ)*l
    ZdX H d (scale d) 2 a r l =
      (-1 : Zas)^l * ((ZlC d M (a + 1) * qInt (scale d) r) *
        (gaussA d M (2*(r : ℤ) + 3) z - gaussA d M (2*(r : ℤ) + 1) z)) := by
  let d := rowGap .typeA n
  let s := scale d
  let M := H + n
  let j := a + d*l
  let b : ℤ := (a : ℤ) + 1
  let z := b + (d : ℤ)*l
  have hd := ZlI hn
  have hs : 0 < s := by dsimp [s, scale, d]; omega
  have he : Odd d := ⟨n - 1, by dsimp [d]; omega⟩
  let C := (1 - qInt s b) * (1 - qInt s (2*b))
  change ZdX H d s 2 a r l = (-1 : Zas)^l * _
  rw [ZlE hs he]
  unfold ZlC
  have hb : ((a + 1 : ℕ) : ℤ) = b := by simp [b]
  have hz : ((j + 1 : ℕ) : ℤ) = z := by simp [j, z, b]; ring
  have hbb : ((2 + 2*a : ℕ) : ℤ) = 2*b := by dsimp [b]; omega
  have hj : (j : ℤ) = z - 1 := by omega
  simp only [hb, hbb]
  change ((-1 : Zas)^l * qInt s (ZdL H d 2 a l) * (1 - qInt s (j + 1 : ℕ)) * _) / C =
    (-1 : Zas)^l * ((qInt 1 (36*(d : ℤ)*b - 12*(2*(M : ℤ)+1)*b^2) / C * qInt s r) * _)
  rw [mul_assoc ((-1 : Zas)^l), mul_assoc ((-1 : Zas)^l), mul_div_assoc]
  apply congrArg ((-1 : Zas)^l * ·)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  have hr := ZlF (H := H) (a := a) (l := l) hd
  change (s : ℤ)*ZdL H d 2 a l = 12*(2*(M : ℤ)+1)*(z^2 - b^2) - 36*(d : ℤ)*(z - b) at hr
  have hS : (s : ℤ) = 24*(d : ℤ) := by simp [s, scale]
  rw [ZlG s, ZlG s, ZlG s, ZlG s, ZlG s, hr, hz,
    ← Zau, gaussA, gaussA]
  apply ZlH <;> rw [hj, hS] <;> ring
theorem ZlK {H n a r : ℕ} (hn : 1 ≤ n) (hd : 0 < rowGap .typeA n) :
    let d := rowGap .typeA n
    let M := H + n
    let s := scale d
    moment H d s 2 a r hd (by unfold s scale; omega) (by decide) =
      (ZlC d M (a + 1) * qInt s r) *
        (ZlB d M (a + 1) (2*(r : ℤ) + 3) hd (by omega) - ZlB d M (a + 1) (2*(r : ℤ) + 1) hd (by omega)) := by
  dsimp only
  let d := rowGap .typeA n
  let M := H + n
  let s := scale d
  let b := a + 1
  let p := Zlw d b hd
  let C := ZlC d M b * qInt s r
  let F := Zlz d M (2*(r : ℤ) + 3) (by dsimp [M]; omega) p
  let G := Zlz d M (2*(r : ℤ) + 1) (by dsimp [M]; omega) p
  have hs : 0 < s := by dsimp [s, scale]; omega
  have hf : Zed H d s 2 a r hd hs (by decide) = C • (F - G) := by
    apply HahnSeries.SummableFamily.ext
    intro l
    have he : (C • (F - G)) l = C * (F l - G l) := HahnSeries.of_symm_smul_of_eq_mul
    rw [he]
    change ZdX H d s 2 a r l = _
    simp only [F, G, ZlA]
    rw [← mul_sub, mul_left_comm C]
    simpa [C, p, Zlw, Zlv, b, Nat.cast_add, Nat.cast_one] using
      (ZlJ (H := H) (a := a) (r := r) (l := l) hn)
  change (Zed H d s 2 a r hd hs (by decide)).hsum =
    C * ((F.hsum - if b = d then 1 else 0) - (G.hsum - if b = d then 1 else 0))
  rw [hf, HahnSeries.SummableFamily.hsum_smul, HahnSeries.SummableFamily.hsum_sub]
  ring
def ZlL (d M : ℕ) (h z : ℤ) : Zas := qInt 1 (12*(2*(M : ℤ)+1)*z^2 - 12*(d : ℤ)*h*z)
theorem ZlM (c : Zas) (F : HahnSeries.SummableFamily ℤ ℚ ℕ) (l : ℕ) : (c • F) l = c * F l :=
  HahnSeries.of_symm_smul_of_eq_mul
theorem ZlN {d M b : ℕ} (h : ℤ) (hd : 0 < d) (hM : 0 < M) (hb : b ≤ d) :
    ZlB d M b h hd hM + qInt 1 (12*(d : ℤ)^2*(2*M+1-h)) * ZlB d M b (4*M+2-h) hd hM =
      if b < d then ZlL d M h b + ZlL d M h ((d : ℤ)-b) else 0 := by
  let c := qInt 1 (12*(d : ℤ)^2*(2*M+1-h))
  let p := Zlw d b hd
  let G (B : ℤ) := Zlx (12*(2*(M : ℤ)+1)) B (by omega) p
  have hp (l : ℕ) : (p l : ℤ) = b + d*l := rfl
  have hneg (F : Zls ℕ) : (-F).hsum = -F.hsum := by
    rw [← zero_sub F, HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_zero, zero_sub]
  have e1 : c * (G (-(12*(d : ℤ)*(4*M+2-h)))).hsum =
      ZlL d M h ((d : ℤ)-b) - (G (12*(d : ℤ)*h)).hsum := by
    rw [← HahnSeries.SummableFamily.hsum_smul]
    refine Zet (f := -G (12*(d : ℤ)*h)) (fun l => ?_) |>.trans ?_
    · rw [ZlM]
      simp only [HahnSeries.SummableFamily.neg_apply, G, Zly, hp, c, pow_succ,
        mul_neg, mul_one, neg_mul, ← Zau, mul_left_comm (qInt _ _) ((-1 : Zas)^l)]
      congr 3
      push_cast
      ring
    · rw [ZlM, hneg, sub_eq_add_neg (ZlL _ _ _ _)]
      congr 1
      simp only [G, Zly, hp, c, ZlL, pow_zero, one_mul, ← Zau]
      congr 1
      push_cast
      ring
  have e2 : (G (-(12*(d : ℤ)*h))).hsum =
      ZlL d M h b - c * (G (12*(d : ℤ)*(4*M+2-h))).hsum := by
    rw [← HahnSeries.SummableFamily.hsum_smul]
    refine Zet (f := -(c • G (12*(d : ℤ)*(4*M+2-h)))) (fun l => ?_) |>.trans ?_
    · rw [HahnSeries.SummableFamily.neg_apply, ZlM]
      simp only [G, Zly, hp, c, pow_succ, mul_neg, mul_one, neg_mul, ← Zau,
        mul_left_comm (qInt _ _) ((-1 : Zas)^l)]
      congr 3
      push_cast
      ring
    · rw [hneg, sub_eq_add_neg (ZlL _ _ _ _)]
      simp only [G, Zly, hp, ZlL, pow_zero, one_mul]
      congr 2
      push_cast
      ring
  have hR (h' : ℤ) : ZlB d M b h' hd hM = (G (-(12*(d : ℤ)*h'))).hsum + (G (12*(d : ℤ)*h')).hsum -
      if b = d then 1 else 0 := by
    simp only [ZlB, Zlz, HahnSeries.SummableFamily.hsum_add, G, p]
  rw [hR, hR, mul_sub, mul_add, e1, e2]
  by_cases h1 : b = d
  · have e3 : ZlL d M h b = c := by simp only [ZlL, h1, c]; congr 1; ring
    have e4 : ZlL d M h ((d : ℤ)-b) = 1 := by simp [ZlL, h1, Zat]
    rw [if_pos h1, if_neg (by omega : ¬b < d), e3, e4]
    ring
  · rw [if_neg h1, if_pos (by omega : b < d)]
    ring
end TypeAGauss
section TypeAReduction
theorem ZlO {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (G : Matrix (Fin d) (Fin (H + d)) Zas) (i j : Fin (H + d)) :
    stack F G i j = if h : i.val < H then F ⟨i, h⟩ j else G ⟨i - H, by omega⟩ j := by
  induction i using Fin.addCases with
  | left i => simp [stack, finSumFinEquiv_symm_apply_castAdd, i.isLt]
  | right i => simp [stack, finSumFinEquiv_symm_apply_natAdd]
theorem ZlP {m : ℕ} (K : ℕ) (hK : K ≤ m) (f : ℕ → ℕ → Zas) :
    (Matrix.of fun y τ : Fin (m + 1) => if y.val = K then 1 else f y τ).det = (-1) ^ K *
      (Matrix.of fun x r : Fin m => f (if x.val < K then x else x + 1) (r + 1) -
        f (if x.val < K then x else x + 1) r).det := by
  set B := Matrix.of fun y τ : Fin (m + 1) => if y.val = K then 1 else f y τ
  let B' : Matrix (Fin (m + 1)) (Fin (m + 1)) Zas := Matrix.of fun y τ =>
    Fin.cases (B y 0) (fun j => B y j.succ - B y j.castSucc) τ
  have h1 : B.det = B'.det := Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1) (fun i => rfl)
    (fun i j => by simp [B'])
  rw [h1, Matrix.det_succ_row B' ⟨K, by omega⟩, Fin.sum_univ_succ, Finset.sum_eq_zero (fun j _ => by
    simp [B', B])]
  simp only [B', B, Fin.val_zero, Fin.cases_zero, Matrix.of_apply, if_true, mul_one, add_zero,
    Fin.succAbove_zero]
  congr 2
  ext x r : 1
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cases_succ, Fin.succAbove, Fin.lt_def,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | (exfalso; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
theorem ZlQ {N : ℕ} (s : ℕ) (m : ℤ) (r : Fin N) :
    qInt s (-(r.val : ℤ)) * rowU s (-1) m r =
      qInt s (-m) * ((if (r.val : ℤ) + 1 = m + 1 then 1 else 0) -
        (if (r.val : ℤ) = m + 1 then 1 else 0)) := by
  simp only [rowU, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Ziv,
    add_left_inj, mul_sub]
  split_ifs with h h' <;> simp only [mul_zero, mul_one, ← Zau] <;>
    first | rfl | (exfalso; omega) | (congr 2; omega)
def ZlR (s : ℕ) (d M σ τ : ℤ) : Zas :=
  (if τ = σ then 1 else 0) -
    qInt s (d*(M-τ)) * (if τ = 2*M-σ then 1 else 0)
theorem ZlS {d n : ℕ} (hd : d+1 = 2*n)
    (K s : ℕ) (σ : ℤ) (r : Fin (K+d)) :
    let M : ℤ := K + (n : ℤ)
    qInt s (-(r.val : ℤ)) * ZiS K d s (-1) (σ-1) r =
      qInt s (1-σ) * (ZlR s d M σ (r.val+1) - ZlR s d M σ r.val) := by
  intro M
  have hD : (d : ℤ) = 2*n-1 := by omega
  have hα : rAlpha K d s (-1) (σ-1) = qInt s (((d : ℤ)-2)*(σ-M)) := by
    unfold rAlpha ZiM
    rw [(show Even ((d : ℤ) - -1).toNat from ⟨n, by omega⟩).neg_one_pow, one_mul]
    congr 1
    unfold M
    rw [show ((d : ℤ) + -1 - 1) * (2*(σ-1) - (2*K + d + -1)) =
      ((d-2)*(σ-((K : ℤ)+n)))*2 by rw [hD]; ring, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  have hC : ZiM K d (-1) - (σ-1) = 2*M-σ-1 := by unfold ZiM M; omega
  have aux (τ : ℤ) :
      qInt s (((d : ℤ)-2)*(σ-M)) * qInt s (-(2*M-σ-1)) *
          (if τ = 2*M-σ then 1 else 0) =
        qInt s (1-σ) * (qInt s (d*(M-τ)) *
          (if τ = 2*M-σ then 1 else 0)) := by
    split
    · subst τ
      rw [mul_one, mul_one, ← Zau, ← Zau]
      congr 1
      ring
    · simp
  rw [ZiS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hα, hC, mul_sub,
    mul_left_comm _ (qInt _ _), ZlQ, ZlQ]
  simp only [ZlR, sub_add_cancel, neg_sub] at aux ⊢
  linear_combination aux r.val - aux (r.val+1)
def foldA (s : ℕ) (d M : ℤ) (f : ℤ → Zas) (τ : ℤ) : Zas :=
  if τ < M then f τ else f τ + qInt s (d*(M-τ)) * f (2*M-τ)
theorem ZlT {m : ℕ} (s : ℕ) (d : ℤ) (M : ℕ) (hl : M < m) (hm : m ≤ 2*M+1)
    (B : Fin m → ℤ → Zas) :
    (Matrix.of fun i (j : Fin m) => foldA s d M (B i) j.val).det =
      2 * (Matrix.of fun i (j : Fin m) => B i j.val).det := by
  let p : Fin m → Fin m := fun j =>
    if h : j.val < M then j else ⟨2*M-j.val, by omega⟩
  let c : Fin m → Zas := fun j =>
    if j.val < M then 0 else qInt s (d*((M : ℤ)-j.val))
  let C : Matrix (Fin m) (Fin m) Zas :=
    1 + Matrix.of fun i j => if i = p j then c j else 0
  have hp (j : Fin m) : p j ≤ j := by
    simp only [p, Fin.le_def]
    split_ifs
    · exact le_rfl
    · change 2*M-j.val ≤ j.val
      omega
  have h : C.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    simp [C, hji.ne', ((hp j).trans_lt hji).ne']
  have diag (i : Fin m) : C i i = if i = ⟨M,hl⟩ then 2 else 1 := by
    by_cases hi : i.val < M
    · simp [C, c, hi, Fin.ext_iff, hi.ne]
    by_cases he : i.val = M
    · simp [C, c, p, Fin.ext_iff, he, Zat, show 2*M-M = M by omega, one_add_one_eq_two]
    have hh : i ≠ p i := by
      intro hh
      have hval := congrArg Fin.val hh
      simp only [p, dif_neg hi] at hval
      omega
    simp [C, hh, show i ≠ ⟨M,hl⟩ from fun h => he (congrArg Fin.val h)]
  let A := Matrix.of fun i (j : Fin m) => B i j.val
  have eq : (Matrix.of fun i (j : Fin m) => foldA s d M (B i) j.val) = A * C := by
    unfold C
    rw [Matrix.mul_add, Matrix.mul_one]
    ext i j : 1
    by_cases hj : j.val < M
    · simp [foldA, c, hj, A, Matrix.mul_apply]
    · have he : ((p j).val : ℤ) = 2*M-(j.val : ℤ) := by simp only [p, dif_neg hj]; omega
      simp [foldA, c, hj, A, Matrix.mul_apply, mul_ite, he, mul_comm]
  rw [eq, Matrix.det_mul, Matrix.det_of_isUpperTriangular h, mul_comm]
  simp [diag, A]
theorem ZlU (s : ℕ) (d M σ τ : ℤ) (hσ : σ < M) (a : Zas) :
    foldA s d M (fun t => a * ZlR s d M σ t) τ = if τ = σ then a else 0 := by
  unfold foldA
  split
  · simp [ZlR, show τ ≠ 2*M-σ by omega, mul_ite]
  · have e : 2*M-τ = σ ↔ τ = 2*M-σ := by omega
    simp only [ZlR, if_neg (by omega : τ ≠ σ), if_neg (by omega : 2*M-τ ≠ 2*M-σ), e, mul_zero, sub_zero]
    ring
theorem ZlV {d M b : ℕ} (hd : 0 < d) (hM : 0 < M) (hb : b ≤ d)
    (a : Zas) (τ : ℤ) :
    foldA (scale d) d M (fun t => a * ZlB d M b (2*t+1) hd hM) τ =
      a * (if τ < M then ZlB d M b (2*τ+1) hd hM else
        if b < d then ZlL d M (2*τ+1) b + ZlL d M (2*τ+1) ((d : ℤ)-b) else 0) := by
  unfold foldA
  split
  · rfl
  · rw [mul_left_comm _ a, ← mul_add, ZlG,
      show (scale d : ℤ) * (d*((M : ℤ)-τ)) = 12*(d : ℤ)^2*(2*M+1-(2*τ+1)) by
        unfold scale
        push_cast
        ring,
      show 2*(2*(M : ℤ)-τ)+1 = 4*M+2-(2*τ+1) by ring, ZlN (2*τ+1) hd hM hb]
def ZlW {n : ℕ} (k : Fin (n + 1) → ℕ) (m : ℕ) : State (Zaa k) m :=
  ⟨fun j => ⟨ZjT k (j.val+1), by have := ZjU k (j.val+1); omega⟩,
    fun i j hij => by
      change ZjT k (j.val+1) ≤ ZjT k (i.val+1)
      have := Zkq k (show i.val+1 ≤ j.val+1 by omega)
      have := ZjU k (i.val+1)
      have := ZjU k (j.val+1)
      omega⟩
theorem ZlX {n m : ℕ} (k : Fin (n+1) → ℕ) (hm : n ≤ m)
    (i : Fin (Zaa k)) : ZaY (ZlW k m) i.rev = rowTag k i.val := by
  obtain ⟨h, hl, hr⟩ := Zku k i.val i.isLt
  apply Zbc (ZaZ _ _) (h.trans hm)
  intro j
  rw [Zbd, Fin.val_rev]
  change Zaa k - (i.val + 1) < ZjT k (j.val+1) ↔ _
  have := ZjU k (j.val+1)
  constructor
  · intro hj
    by_contra! he
    have := Zkq k (show rowTag k i.val+1 ≤ j.val+1 by omega)
    omega
  · intro hj
    have := Zkq k (show j.val+1 ≤ rowTag k i.val from hj)
    omega
def dOmit {n : ℕ} (k : Fin (n+1) → ℕ) (j : ℕ) := j + ZjS k (j+1)
theorem ZlY {n : ℕ} (k : Fin (n+1) → ℕ) (j : Fin n) :
    dOmit k j.val + Zlb k j = Zaa k + n := by
  have h := ZjU k (j.val+1)
  unfold ZjT at h
  rw [Finset.sum_filter] at h
  unfold dOmit Zlb
  simp only [Nat.succ_le_iff] at h
  omega
theorem ZlZ {n : ℕ} (k : Fin (n+1) → ℕ) (j : ℕ) (hj : n ≤ j) :
    dOmit k j = Zaa k + j := by
  have h : ZjS k (j+1) = Zaa k := by
    unfold ZjS Zaa
    rw [Finset.filter_true_of_mem (fun i _ => by omega)]
  rw [dOmit, h, add_comm]
theorem Zma {H d : ℕ} (P : Matrix (Fin H) (Fin H) Zas)
    (F : Matrix (Fin H) (Fin (H+d)) Zas) (G : Matrix (Fin d) (Fin (H+d)) Zas) :
    (stack (P * F) G).det = P.det * (stack F G).det := by
  rw [Zfk, Zfk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (P * F).submatrix id (Zbe i).val =
    P * F.submatrix id (Zbe i).val by rfl, Matrix.det_mul, mul_assoc]
theorem Zmb {n m : ℕ} (k : Fin (n+1) → ℕ) (hm : n ≤ m)
    (a : ℕ → Zas) (B : Fin m → ℕ → Zas) :
    (stack (fun i j => if j.val = rowTag k i.val + i.val then a i.val else 0)
      (fun i j => B i j.val) (H := Zaa k)).det =
      (∏ i : Fin (Zaa k), a i.val) *
        ((-1) ^ (∑ i : Fin (Zaa k), rowTag k i.val) *
          (Matrix.of fun i j : Fin m => B i (dOmit k j.val)).det) := by
  let h := ZlW k m
  have hs : Zfh h = (-1) ^ (∑ i : Fin (Zaa k), rowTag k i.val) := by
    rw [Zfh, ← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, h, ZlX k hm]
  have hc (j : Fin m) : (Zbk (Zbe h) j).val = dOmit k j.val := by
    rw [ZiV]
    change j.val + (Zaa k - ZjT k (j.val+1)) = j.val + ZjS k (j.val+1)
    have := ZjU k (j.val+1)
    omega
  let F : Matrix (Fin (Zaa k)) (Fin (Zaa k + m)) Zas :=
    fun i j => if j.val = rowTag k i.val + i.val then a i.val else 0
  let P := Matrix.diagonal (fun i : Fin (Zaa k) => a i.val)
  have he : F = P * ZeV (Zbe h).val := by
    apply Matrix.ext
    intro i j
    simp [P, Matrix.diagonal_mul, F, ZeV, h, Zbe, Fin.ext_iff, ZlX k hm, mul_ite, eq_comm]
  let G : Matrix (Fin m) (Fin (Zaa k + m)) Zas := fun i j => B i j.val
  change (stack F G).det = _
  rw [he, Zma, Zfj, Zfi, hs]
  simp only [P, Matrix.det_diagonal]
  congr 3
  ext i j : 1
  exact congrArg (B i) (hc j)
def dPivot {n : ℕ} (k : Fin (n+1) → ℕ) (i : ℕ) : ℤ := (rowTag k i : ℤ) + i
def aFrame {n : ℕ} (k : Fin (n+1) → ℕ) (s : ℕ) :
    Matrix (Fin (Zaa k)) (Fin (Zaa k + rowGap .typeA n)) Zas :=
  fun i => ZiS (Zaa k) (rowGap .typeA n) s (-1) (dPivot k i.val - 1)
theorem Zmc {n s : ℕ} (k : Fin (n+1) → ℕ)
    (G : Matrix (Fin (rowGap .typeA n)) (Fin (Zaa k + rowGap .typeA n)) Zas) :
    (stack (aFrame k s) G).det =
      (-qInt s 1) ^ k 0 * (stack (ZkA .typeA s k) G).det := by
  let H := Zaa k
  let F := ZkA .typeA s k
  let v (i : Fin H) : Zas := if i.val < k 0 then -qInt s 1 else 1
  let T : Matrix (Fin H) (Fin H) Zas := Matrix.of fun i j =>
    if hi : 0 < i.val ∧ i.val < k 0 then
      if (⟨i.val-1, by omega⟩ : Fin H) = j then 1 else 0 else 0
  let P := Matrix.diagonal v + T
  have ht (i j : Fin H) (h : i ≤ j) : T i j = 0 := by
    simp only [T, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hp : P.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [P, hij.ne, ht i j hij.le]
  have hc : k 0 ≤ H := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have hdet : P.det = (-qInt s 1) ^ k 0 := by
    rw [P.det_of_isLowerTriangular hp]
    have hcard := ZcU 0 _ hc
    simp only [zero_le, true_and, Nat.sub_zero] at hcard
    simp only [P, Matrix.add_apply, ht _ _ le_rfl, add_zero, Matrix.diagonal_apply_eq, v,
      Finset.prod_ite, Finset.prod_const, one_pow, mul_one, hcard]
  have hF (i : Fin H) (hi : i.val < k 0) (j : Fin (H + rowGap .typeA n)) :
      F i j = Ziv i.val j := if_pos hi
  have he : aFrame k s = P * F := by
    apply Matrix.ext
    intro i j
    change _ = ((Matrix.diagonal v + T) * F) i j
    rw [Matrix.add_mul, Matrix.add_apply, Matrix.diagonal_mul]
    by_cases hi : i.val < k 0
    · have h₀ := Zkv k 0 i.val (by simp [ZkD]) (by simpa [ZkD] using hi)
      have hv : dPivot k i.val = i.val := by simp [dPivot, h₀]
      have hm : (T * F) i j = Ziv ((i.val : ℤ)-1) j := by
        by_cases h : 0 < i.val
        · let p : Fin H := ⟨i.val-1, by omega⟩
          have h' : (p.val : ℤ) = i.val - (1 : ℤ) := by dsimp [p]; omega
          rw [← h', ← hF p (by dsimp [p]; omega)]
          simp [Matrix.mul_apply, T, hi, h, p]
        · have hz : (j.val : ℤ) ≠ (i.val : ℤ)-1 := by omega
          simp [Matrix.mul_apply, T, h, Ziv, hz]
      unfold aFrame
      rw [hv, Zka _ _ j (by unfold ZiM; omega), hm, hF i hi]
      simp [v, hi, rowU, sub_eq_add_neg, add_comm]
    · have hn : rowTag k i.val ≠ 0 := by
        intro h
        have hr := (Zku k i.val i.isLt).2.2
        rw [h, show 0 + 1 = (0 : Fin (n+1)).val + 1 by rfl, ZjV, Fin.val_zero, ZkD] at hr
        exact hi (by simpa using hr)
      have hm : (T * F) i j = 0 := by simp [Matrix.mul_apply, T, hi]
      rw [hm, add_zero, show v i = 1 from if_neg hi, one_mul]
      unfold F
      rw [← ZkW]
      simp [Zke, Zkw, ZkD, hn, scanR, Zkd, aFrame, dPivot, add_comm]
  rw [he, Zma, hdet]
def Zmd {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (y : ℕ) (τ : ℤ) : Zas :=
  let d := rowGap .typeA n
  let K := Zaa k
  let M := K+n
  let s := scale d
  if y < K then qInt s (1-dPivot k y) * ZlR s d M (dPivot k y) τ
  else ZlC d M (y-K) * ZlB d M (y-K) (2*τ+1)
    (by have := ZlI hn; dsimp [d]; omega) (by dsimp [M]; omega)
def Zme {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) :
    Matrix (Fin (Zaa k + rowGap .typeA n + 1))
      (Fin (Zaa k + rowGap .typeA n + 1)) Zas :=
  fun y τ => if y.val = Zaa k then 1 else Zmd k hn y.val τ.val
def dScale (K d : ℕ) : Zas :=
  (-1)^K * (∏ r : Fin (K+d), qInt (scale d) (-(r.val : ℤ)))
theorem Zmf {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (hd : 0 < rowGap .typeA n) :
    let d := rowGap .typeA n
    let s := scale d
    let K := Zaa k
    (Zme k hn).det = dScale K d * (-qInt s 1) ^ k 0 *
      (stack (ZkA .typeA s k) (Zee K d s 2 hd (by unfold s scale; omega) (by decide))).det := by
  let d := rowGap .typeA n
  let K := Zaa k
  let s := scale d
  let G := Zee K d s 2 hd (by unfold s scale d; omega) (by decide)
  let C := stack (aFrame k s) G
  let f (y τ : ℕ) := Zmd k hn y τ
  let v (r : Fin (K+d)) := qInt s (-(r.val : ℤ))
  have he (x r : Fin (K+d)) :
      f (if x.val < K then x.val else x.val + 1) (r.val + 1) -
        f (if x.val < K then x.val else x.val + 1) r.val = v r * C x r := by
    unfold C
    rw [ZlO]
    by_cases h : x.val < K
    · unfold K at h
      simp only [K, h, if_true, dif_pos, f, Zmd, Nat.cast_add, Nat.cast_one, ← mul_sub]
      exact (ZlS (ZlI hn) K s (dPivot k x.val) r).symm
    · have hh : ¬ x.val + 1 < K := by omega
      have hsub : x.val + 1 - K = x.val - K + 1 := by omega
      unfold K at h hh hsub
      simp only [K, if_neg h, dif_neg h, f, Zmd, if_neg hh, hsub, Nat.cast_add, Nat.cast_one,
        show 2*((r.val : ℤ)+1)+1 = 2*r.val+3 by ring, G, Zee, s, d]
      rw [ZlK hn hd]
      have hv : v r * qInt s r.val = 1 := by unfold v; rw [← Zau, neg_add_cancel, Zat]
      rw [← mul_assoc (v r), ← mul_assoc (v r), mul_right_comm (v r), hv, one_mul, mul_sub]
  refine (ZlP (m := K+d) K (by omega) f).trans ?_
  simp_rw [he]
  rw [Matrix.det_mul_row]
  change (-1)^K * ((∏ r, v r) * (stack (aFrame k s) G).det) = _
  rw [Zmc]
  simp only [dScale, v, K, d, s, G, mul_assoc]
def aEntry {d M : ℕ} (hd : 0 < d) (hM : 0 < M) (b τ : ℕ) : Zas :=
  if b = 0 then
    if τ < M then 1 else 1 + qInt (scale d) (d*((M : ℤ)-τ))
  else if τ < M then ZlB d M b (2*(τ : ℤ)+1) hd hM
  else if b < d then ZlL d M (2*(τ : ℤ)+1) b + ZlL d M (2*(τ : ℤ)+1) ((d : ℤ)-b) else 0
def Zmg {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (hd : 0 < rowGap .typeA n) :
    Matrix (Fin (rowGap .typeA n+1)) (Fin (rowGap .typeA n+1)) Zas :=
  Matrix.of fun i j => aEntry hd (show 0 < Zaa k+n by omega) i.val (dOmit k j.val)
def Zmh {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) : Zas :=
  (∏ i : Fin (Zaa k), qInt (scale d) (1-dPivot k i.val)) *
    ((-1) ^ (∑ i : Fin (Zaa k), rowTag k i.val) *
      ∏ a : Fin d, ZlC d (Zaa k+n) (a.val+1))
theorem Zmi {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (hd : 0 < rowGap .typeA n) :
    2 * (Zme k hn).det = Zmh k (rowGap .typeA n) * (Zmg k hn hd).det := by
  let K := Zaa k
  let d := rowGap .typeA n
  let M := K+n
  let s := scale d
  have hM : 0 < M := by dsimp [M]; omega
  have hdn : d+1 = 2*n := ZlI hn
  let a (i : ℕ) := qInt s (1-dPivot k i)
  let g (i : Fin (d+1)) : Zas := if i.val = 0 then 1 else ZlC d M i.val
  let B (i : Fin (d+1)) (τ : ℕ) := g i * aEntry hd hM i.val τ
  let A (i : Fin (K+d+1)) (τ : ℤ) :=
    if i.val = K then (1 : Zas) else Zmd k hn i.val τ
  let F : Matrix (Fin K) (Fin (K+(d+1))) Zas :=
    fun i j => if j.val = rowTag k i.val + i.val then a i.val else 0
  let G : Matrix (Fin (d+1)) (Fin (K+(d+1))) Zas := fun i j => B i j.val
  have hf : (Matrix.of fun i (j : Fin (K+d+1)) => foldA s d M (A i) j.val) = stack F G := by
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply, ZlO]
    by_cases hi : i.val < K
    · rw [dif_pos hi]
      have hp : dPivot k i.val < M := by
        have := (Zku k i.val hi).1
        unfold dPivot M K
        unfold K at hi
        omega
      have hA : A i = fun τ => a i.val * ZlR s d M (dPivot k i.val) τ := by
        funext τ
        unfold A
        rw [if_neg hi.ne, Zmd, if_pos hi]
      rw [hA, ZlU _ _ _ _ _ hp]
      simp only [F, dPivot, ← Nat.cast_add, Nat.cast_inj]
    · rw [dif_neg hi]
      let b : Fin (d+1) := ⟨i.val-K, by omega⟩
      change _ = B b j.val
      by_cases he : i.val = K
      · have hb : b.val = 0 := by dsimp [b]; omega
        simp only [A, he, if_true, foldA, B, g, hb, aEntry, s, Int.ofNat_lt, mul_one, one_mul]
        simp [d]
      · have hb : b.val ≠ 0 := by dsimp [b]; omega
        have hA : A i = fun τ => ZlC d M b.val * ZlB d M b.val (2*τ+1) hd hM := by
          funext τ
          unfold A
          rw [if_neg he, Zmd, if_neg hi]
        rw [hA, ZlV hd hM (show b.val ≤ d by omega)]
        simp only [B, g, aEntry, if_neg hb, Int.ofNat_lt]
  have he : 2 * (Zme k hn).det = (stack F G).det :=
    (ZlT s d M (by unfold M; omega) (by unfold M; omega) A).symm.trans (congrArg Matrix.det hf)
  refine he.trans ((Zmb k (m := d+1) (by omega) a B).trans ?_)
  have hg : (∏ i, g i) = ∏ a : Fin d, ZlC d M (a.val+1) := by
    rw [Fin.prod_univ_succ]
    simp [g]
  have hB : (Matrix.of fun i j : Fin (d+1) => B i (dOmit k j.val)).det =
      (∏ i, g i) * (Zmg k hn hd).det := Matrix.det_mul_column g (Zmg k hn hd)
  rw [hB, hg]
  simp only [Zmh, a, s, M, K, d, mul_assoc]
def Zmj {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) : ℤ :=
  ((Zaa k : ℤ)+1)*d.choose 2 + (Zaa k : ℤ)*d -
    ∑ i : Fin (n+1), (i.val.choose 2 : ℤ)*k i
theorem Zmk {n : ℕ} (k : Fin (n+1) → ℕ) :
    (∑ i : Fin (Zaa k), rowTag k i.val) = ∑ i : Fin (n+1), i.val*k i := by
  have ht (i : Fin (n+1)) (j : Fin (k i)) : rowTag k (Zkt k ⟨i,j⟩).val = i.val := by
    change rowTag k (ZjS k i.val + j.val) = i.val
    exact Zkv k i _ (by omega) (by have := j.isLt; omega)
  rw [← Equiv.sum_comp (Zkt k), Fintype.sum_sigma]
  simp [ht, mul_comm]
theorem Zml {n : ℕ} (k : Fin (n+1) → ℕ) :
    (-1 : Zas) ^ (∑ i : Fin (n+1), (i.val-1)*k i) * (-1) ^ (∑ i : Fin (n+1), i.val*k i) =
      (-1) ^ Zaa k * (-1) ^ k 0 := by
  have he : (∑ i : Fin (n+1), i.val*k i) =
      (∑ i : Fin (n+1), (i.val-1)*k i) + ∑ i : Fin n, k i.succ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i : Fin (n+1) => (i.val-1)*k i)]
    simp [add_mul, Finset.sum_add_distrib]
  rw [he, pow_add, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    Zaa, Fin.sum_univ_succ, pow_add, mul_right_comm, ← mul_pow]
  simp
theorem Zmm {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) :
    (Zaa k : ℤ)*d.choose 2 - (∑ i : Fin (n+1), ((i.val-1).choose 2 : ℤ)*k i) +
      (∑ i : Fin (Zaa k), (1-dPivot k i.val)) =
    (∑ r : Fin (Zaa k+d), -(r.val : ℤ)) + 1*k 0 + Zmj k d := by
  have hc (m : ℕ) : (∑ i : Fin m, (i.val : ℤ)) = m.choose 2 := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id, Nat.choose_two_right]
  have he : (∑ i : Fin (n+1), ((i.val-1).choose 2 : ℤ)*k i) +
      ((∑ i : Fin (n+1), i.val*k i : ℕ) : ℤ) + k 0 =
      (∑ i : Fin (n+1), (i.val.choose 2 : ℤ)*k i) + Zaa k := by
    unfold Zaa
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.zero_sub,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_succ, Nat.cast_add, Nat.cast_zero,
      Nat.cast_sum, Nat.cast_mul, zero_mul, add_mul, one_mul, Finset.sum_add_distrib]
    ring
  simp only [dPivot, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_neg_distrib, hc, ← Nat.cast_sum, Zmk, Zmj]
  have h := ZdO (Zaa k + d)
  rw [Nat.cast_add] at h
  linarith only [he, h, ZdO (Zaa k), ZdO d]
theorem Zmn {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) :
    let s := scale d
    let K := Zaa k
    ZkB d s k * Zmh k d =
      dScale K d * (-qInt s 1) ^ k 0 *
        (qInt s (Zmj k d) * ∏ a : Fin d, ZlC d (K+n) (a.val+1)) := by
  dsimp only [ZkB, Zmh, dScale]
  rw [Zdi, Zdi, Zmk, neg_eq_neg_one_mul (qInt _ _), mul_pow, Zax]
  have h := congrArg (qInt (scale d)) (Zmm k d)
  rw [Zau, Zau, Zau] at h
  have hs := congrArg₂ (· * ·) (Zml k) h
  linear_combination (∏ a : Fin d, ZlC d (Zaa k+n) (a.val+1)) * hs
theorem Zmo {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (hd : 0 < rowGap .typeA n) :
    let K := Zaa k
    let d := rowGap .typeA n
    let s := scale d
    2 * ZaN s (Zaq .typeA k) =
      qInt s (Zmj k d) * ZeR d s 2 *
        (∏ a : Fin d, ZlC d (K+n) (a.val+1)) * (Zmg k hn hd).det := by
  let K := Zaa k
  let d := rowGap .typeA n
  let s := scale d
  have hs : 0 < s := by unfold s scale d; omega
  have hz : dScale K d * (-qInt s 1) ^ k 0 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun _ _ => Zaw _ _)) (pow_ne_zero _ (neg_ne_zero.mpr (Zaw _ _)))
  dsimp only
  rw [Zla .typeA k hd (ZkZ hn hs k)]
  apply mul_left_cancel₀ hz
  rw [mul_left_comm _ 2, mul_left_comm _ (ZkB _ _ _ * _),
    ← Zmf k hn hd, mul_left_comm 2,
    Zmi k hn hd, mul_mul_mul_comm, Zmn]
  dsimp only [K, s, d]
  ring
end TypeAReduction
section TypeABlocks
def aMix {d : ℕ} (n : ℕ) (A : Matrix (Fin (d+1)) (Fin (d+1)) Zas) :
    Matrix (Fin (d+1)) (Fin (d+1)) Zas :=
  fun i j => A i j - if 0 < i.val ∧ i.val < n then A ⟨d-i.val, by omega⟩ j else 0
theorem Zmp {d n : ℕ} (hd : d+1 = 2*n) (A : Matrix (Fin (d+1)) (Fin (d+1)) Zas) :
    (aMix n A).det = A.det := by
  let T : Matrix (Fin (d+1)) (Fin (d+1)) Zas := Matrix.of fun i j =>
    if 0 < i.val ∧ i.val < n then if (⟨d-i.val, by omega⟩ : Fin (d+1)) = j then 1 else 0 else 0
  have h (i j : Fin (d+1)) (hij : j ≤ i) : T i j = 0 := by
    simp only [T, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hu : (1-T).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [hij.ne', h _ _ hij.le]
  have he : aMix n A = (1-T) * A := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    ext i j : 1
    by_cases hi : 0 < i.val ∧ i.val < n <;> simp only [aMix, Matrix.sub_apply, Matrix.mul_apply,
      T, Matrix.of_apply, hi, ite_false] <;> simp
  rw [he, Matrix.det_mul, Matrix.det_of_isUpperTriangular hu]
  simp [h _ _ le_rfl]
def aTop {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (hd : 0 < rowGap .typeA n) :
    Matrix (Fin n) (Fin n) Zas :=
  Matrix.of fun i j =>
    let d := rowGap .typeA n
    let R (b : ℕ) := ZlB d (Zaa k+n) b (2*(dOmit k j.val : ℤ)+1) hd (by omega)
    R (if i.val = 0 then d else i.val) -
      if 0 < i.val ∧ i.val < n then R (d-i.val) else 0
def Zmq (n d M : ℕ) : Matrix (Fin n) (Fin n) Zas :=
  Matrix.of fun i j =>
    let h := 2*((M : ℤ)+j.val)+1
    if n+i.val = d then 1 + qInt (scale d) (d*((M : ℤ)-(M+j.val)))
    else ZlL d M h ((n : ℤ)+i.val) + ZlL d M h ((d : ℤ)-(n+i.val))
theorem Zmr {n d M : ℕ} (hd : 0 < d) (hM : 0 < M) (hdn : d+1 = 2*n)
    (b τ : ℕ) (hb : 0 < b) (hb' : b < n) (hτ : M ≤ τ) :
    aEntry hd hM b τ - (if 0 < b ∧ b < n then aEntry hd hM (d-b) τ else 0) = 0 := by
  have h₁ : b < d := by omega
  have h₂ : d-b < d := by omega
  have h₃ : d-b ≠ 0 := by omega
  simp only [aEntry, if_neg hb.ne', if_neg h₃, if_neg (not_lt.mpr hτ), if_pos h₁, if_pos h₂,
    Nat.cast_sub h₁.le, sub_sub_cancel, if_pos (And.intro hb hb')]
  ring
set_option maxHeartbeats 600000 in
theorem Zms {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (hd : 0 < rowGap .typeA n) :
    (Zmg k hn hd).det = -((aTop k hn hd).det *
      (Zmq n (rowGap .typeA n) (Zaa k+n)).det) := by
  let d := rowGap .typeA n
  let M := Zaa k + n
  have hM : 0 < M := by unfold M; omega
  have hdn : d+1 = 2*n := ZlI hn
  let σ := Equiv.swap (0 : Fin (d+1)) (Fin.last d)
  let A := (aMix n (Zmg k hn hd)).submatrix σ id
  let e : Fin n ⊕ Fin n ≃ Fin (d+1) := finSumFinEquiv.trans (finCongr (by omega))
  let L (i : Fin n) := e (Sum.inl i)
  let R (i : Fin n) := e (Sum.inr i)
  have hl (i : Fin n) : (L i).val = i.val := rfl
  have hr (i : Fin n) : (R i).val = n+i.val := rfl
  have hlo (i : Fin n) : dOmit k (L i).val < M := by
    rw [hl]
    have := ZlY k i
    unfold Zlb at this
    unfold M
    omega
  have hhi (j : Fin n) : dOmit k (R j).val = M + j.val := by
    rw [hr, ZlZ k _ (by omega), ← add_assoc]
  have hu (i : Fin n) (j : Fin (d+1)) :
      A (L i) j = aEntry hd hM (if i.val = 0 then d else i.val) (dOmit k j.val) -
        if 0 < i.val ∧ i.val < n then aEntry hd hM (d-i.val) (dOmit k j.val) else 0 := by
    have hne : L i ≠ Fin.last d := by rw [Ne, Fin.ext_iff, hl, Fin.val_last]; omega
    have hz : L i = 0 ↔ i.val = 0 := by rw [Fin.ext_iff, hl, Fin.val_zero]
    simp only [A, Matrix.submatrix_apply, id_eq, σ, Equiv.swap_apply_def, hz, if_neg hne]
    by_cases hi : i.val = 0
    · simp only [hi, if_true, aMix, Zmg, Matrix.of_apply, Fin.val_last,
        if_neg (by omega : ¬ (0 < d ∧ d < n)), lt_self_iff_false, false_and, if_false]
    · simp only [if_neg hi, aMix, Zmg, Matrix.of_apply, hl, d, M]
  have h11 (i j : Fin n) : A (L i) (L j) = aTop k hn hd i j := by
    rw [hu]
    have hp : (if i.val = 0 then d else i.val) ≠ 0 := by split <;> omega
    have hq : d-i.val ≠ 0 := by omega
    simp only [aEntry, if_neg hp, if_neg hq, if_pos (hlo j)]
    simp only [hl, aTop, Matrix.of_apply, d, M]
  have h12 (i : Fin n) (j : Fin n) : A (L i) (R j) = 0 := by
    rw [hu, hhi]
    by_cases hi : i.val = 0
    · simp only [hi, if_true, aEntry, if_neg (show d ≠ 0 by omega),
        if_neg (show ¬ M+j.val < M by omega), if_neg (show ¬ d < rowGap .typeA n by unfold d; omega), lt_self_iff_false, false_and, if_false, sub_zero]
    · rw [if_neg hi]
      exact Zmr hd hM hdn _ _ (by omega) i.isLt (by omega)
  have h22 (i j : Fin n) : A (R i) (R j) = Zmq n d M i j := by
    have hz : R i ≠ 0 := by rw [Ne, Fin.ext_iff, hr, Fin.val_zero]; omega
    have he : R i = Fin.last d ↔ n+i.val = d := by rw [Fin.ext_iff, hr, Fin.val_last]
    simp only [A, Matrix.submatrix_apply, id_eq, σ, Equiv.swap_apply_def, if_neg hz, he]
    by_cases hi : n+i.val = d
    · simp only [if_pos hi, aMix, Zmg, Matrix.of_apply, Fin.val_zero, lt_self_iff_false,
        false_and, if_false, sub_zero, aEntry, if_true, Zmq, hhi, M, d, if_neg (show ¬ Zaa k+n+j.val < Zaa k+n by omega),
        Nat.cast_add]
    · simp only [if_neg hi, aMix, Zmg, Matrix.of_apply, hr i, aEntry, Zmq, hhi,
        if_neg (by omega : ¬ (0 < n+i.val ∧ n+i.val < n)), sub_zero,
        if_neg (by omega : n+i.val ≠ 0), if_neg (show ¬ M+j.val < Zaa k+n by unfold M; omega),
        if_pos (show n+i.val < rowGap .typeA n by unfold d at *; omega), Nat.cast_add]
      rfl
  have he : A.submatrix e e =
      Matrix.fromBlocks (aTop k hn hd) 0 (A.submatrix R L) (Zmq n d M) := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j
    · exact h11 _ _
    · exact h12 _ _
    · rfl
    · exact h22 _ _
  have ha : A.det = - (Zmg k hn hd).det := by
    unfold A σ
    rw [Matrix.det_permute, Zmp hdn, Equiv.Perm.sign_swap (by
      rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega)]
    simp
  rw [← Matrix.det_submatrix_equiv_self e, he, Matrix.det_fromBlocks_zero₁₂] at ha
  exact (neg_eq_iff_eq_neg.mp ha.symm)
end TypeABlocks
section TypeATop
theorem Zmt (d b : ℕ) (hd : 0 < d) (l : ℕ) :
    Zlw d b hd l = (b : ℤ)+d*l := rfl
theorem Zmu (f : Zls ℤ) (g h : Zls ℕ)
    (hg : ∀ l : ℕ, f l = g l) (hh : ∀ l : ℕ, f (Int.negSucc l) = h l) :
    f.hsum = g.hsum + h.hsum := by
  let p : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  let q : ℕ ↪ ℤ := ⟨Int.negSucc, fun _ _ he => Int.negSucc.inj he⟩
  have he : f = g.embDomain p + h.embDomain q := by
    apply HahnSeries.SummableFamily.ext
    intro r
    rw [HahnSeries.SummableFamily.add_apply]
    cases r with
    | ofNat l =>
      change f l = g.embDomain p (p l) + h.embDomain q (p l)
      rw [HahnSeries.SummableFamily.embDomain_image,
        HahnSeries.SummableFamily.embDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h), add_zero, hg]
    | negSucc l =>
      change f (Int.negSucc l) = g.embDomain p (q l) + h.embDomain q (q l)
      rw [HahnSeries.SummableFamily.embDomain_image,
        HahnSeries.SummableFamily.embDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h), zero_add, hh]
  rw [he, HahnSeries.SummableFamily.hsum_add, HahnSeries.SummableFamily.hsum_embDomain,
    HahnSeries.SummableFamily.hsum_embDomain]
def aSign (r : ℤ) : Zas := HahnSeries.C (Zln .typeA r)
theorem Zmv (r : ℤ) : aSign (r-1) = -aSign r := by
  simp only [aSign, Zln, true_and]
  split_ifs <;> first | omega | simp
theorem Zmw (l : ℕ) : aSign l = (-1 : Zas)^l := by
  induction l with
  | zero => simp [aSign, Zln]
  | succ l ih =>
    have h := Zmv (l+1)
    rw [add_sub_cancel_right, ih] at h
    rw [Nat.cast_succ, pow_succ, mul_neg_one, h, neg_neg]
theorem Zmx (l : ℕ) : aSign (Int.negSucc l) = -(-1 : Zas)^l := by
  rw [← Zmw]
  simp only [aSign, Zln, true_and, Int.negSucc_eq]
  split_ifs <;> first | omega | simp
def altZ (d M j : ℕ) (h : ℤ) (hd : 0 < d) : Zls ℤ :=
  HahnSeries.SummableFamily.smulFamily (Zln .typeA)
    (Zlu (12*(2*(M : ℤ)+1)) (-(12*(d : ℤ)*h)) (by omega) (Zlv d j hd))
theorem Zmy (d M j : ℕ) (h : ℤ) (hd : 0 < d) (r : ℤ) :
    altZ d M j h hd r = aSign r * ZlL d M h (j+d*r) := by
  change Zln .typeA r • qInt 1 (12*(2*(M : ℤ)+1)*((j : ℤ)+d*r)^2 +
    -(12*(d : ℤ)*h)*((j : ℤ)+d*r)) = _
  simp only [aSign, Zln, true_and, ZlL, neg_mul, ← sub_eq_add_neg]
  split <;> simp
theorem Zmz (F : Zls ℕ) : (-F).hsum = -F.hsum := by
  rw [← zero_sub F, HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_zero, zero_sub]
theorem ZmA {d M j : ℕ} (h : ℤ) (hd : 0 < d) (hM : 0 < M) (hj : j < d) :
    (altZ d M j h hd + altZ d M j (-h) hd).hsum =
      if j = 0 then -2 * ZlB d M d h hd hM else
        ZlB d M j h hd hM - ZlB d M (d-j) h hd hM := by
  let F (b : ℕ) := Zlz d M h hM (Zlw d b hd)
  have ha (r : ℤ) : (altZ d M j h hd + altZ d M j (-h) hd) r =
      aSign r * gaussA d M h ((j : ℤ)+d*r) := by
    simp only [HahnSeries.SummableFamily.add_apply, Zmy, gaussA, ZlL, mul_neg, neg_mul,
      sub_neg_eq_add, mul_add (aSign r)]
  rw [Zmu _ (F j) (-(F (d-j))) (fun l => by
    rw [ha, Zmw]; simp only [F, ZlA, Zmt])
    (fun l => by
      rw [ha, Zmx, HahnSeries.SummableFamily.neg_apply]
      have he : (j : ℤ)+d*Int.negSucc l = -Zlw d (d-j) hd l := by
        simp [Zmt, Nat.cast_sub hj.le, Int.negSucc_eq]
        ring
      simp only [F, ZlA, he, gaussA, neg_sq, mul_neg, neg_mul, sub_neg_eq_add,
        ← sub_eq_add_neg, add_comm]), Zmz]
  by_cases hz : j = 0
  · subst j
    have he : (F 0).hsum = F 0 0 + (-(F d)).hsum := by
      apply Zet
      intro l
      have hidx : Zlw d 0 hd (l+1) = Zlw d d hd l := by
        simp [Zmt]
        ring
      simp [F, ZlA, hidx, pow_succ]
    have h0 : F 0 0 = 2 := by
      simp [F, ZlA, Zmt, gaussA, Zat]
      norm_num
    rw [he, h0, Nat.sub_zero, if_pos rfl, ZlB, if_pos rfl, Zmz]
    unfold F
    ring
  · simp [F, ZlB, hz, hj.ne, show d-j ≠ d by omega, sub_eq_add_neg]
theorem ZmB {d M j : ℕ} (hd : 0 < d) (h : ℤ) (F : Zls ℤ)
    (c : Zas) (he : ∀ r, let z := (j : ℤ) + d*r
      c * F r = aSign r * (ZlL d M h z - ZlL d M h (d-z))) :
    c * F.hsum = (altZ d M j h hd + altZ d M j (-h) hd).hsum := by
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  have hf : c • F = altZ d M j h hd +
      HahnSeries.SummableFamily.Equiv e (altZ d M j (-h) hd) := by
    apply HahnSeries.SummableFamily.ext
    intro r
    have hs : (c • F) r = c * F r := HahnSeries.of_symm_smul_of_eq_mul
    rw [hs, he, HahnSeries.SummableFamily.add_apply]
    change _ = altZ _ _ _ _ _ r + altZ _ _ _ _ _ (r-1)
    rw [Zmy, Zmy, Zmv, neg_mul, ← sub_eq_add_neg, mul_sub]
    congr 2
    unfold ZlL
    congr 1
    ring
  rw [← HahnSeries.SummableFamily.hsum_smul, hf, HahnSeries.SummableFamily.hsum_add,
    HahnSeries.SummableFamily.hsum_equiv, HahnSeries.SummableFamily.hsum_add]
theorem qRat_A (d H : ℕ) (z : ℤ) :
    qRat (scale d) ((H : ℚ)*z) = qInt 1 (24*(d : ℤ)*H*z) := by
  have he : (scale d : ℚ) * ((H : ℚ)*z) = ((24*(d : ℤ)*H*z : ℤ) : ℚ) := by
    unfold scale
    push_cast
    ring
  simp only [qRat, qInt, he, Int.floor_intCast, Nat.cast_one, one_mul]
def ZmC (d M j : ℕ) := qInt 1 (12*(2*(M : ℤ)+1)*((j : ℤ)^2-d*j))
def ZmD (d n H : ℕ) := qInt 1 (24*(d : ℤ)*H*(n-1))
theorem ZmE {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (i j : Fin n) (r : ℤ) :
    let d := rowGap .typeA n
    let M := Zaa k+n
    let z := (j.val : ℤ)+d*r
    let h := 2*(dOmit k i.val : ℤ)+1
    ZmC d M j.val * ZmD d n (Zlb k i) * Zlo .typeA (scale d) k i j r =
      aSign r * (ZlL d M h z - ZlL d M h (d-z)) := by
  let d := rowGap .typeA n
  let M := Zaa k+n
  have hm : Zlc .typeA k = 2*M+1 := by simp [Zlc, M]; omega
  have hu : (dOmit k i.val : ℤ) = M - (Zlb k i : ℤ) := by
    have := ZlY k i
    unfold M
    omega
  have hd : (d : ℤ) = 2*(n : ℤ)-1 := by have := ZlI hn; unfold d; omega
  have hq := Int.mul_ediv_cancel' (Int.even_mul_pred_self r).two_dvd
  dsimp only
  simp only [Zlo, Zld, show Family.typeA ≠ .typeD by decide, if_false, if_true,
    sub_zero, hm, qRat_A, hu, ZmC, ZmD, aSign, ZlL, ← sub_eq_add_neg,
    ← show d = rowGap .typeA n from rfl, ← show M = Zaa k+n from rfl]
  rw [ZlG (scale d), mul_assoc (HahnSeries.C _), mul_left_comm _ (HahnSeries.C _)]
  apply congrArg (HahnSeries.C _ * ·)
  rw [← mul_assoc, mul_sub (_ : Zas)]
  simp only [← Zau, Zlh, Zll, scale]
  congr 2 <;> push_cast <;> rw [hd] <;>
    linear_combination (12*(2*(n : ℤ)-1)^2*(2*(M : ℤ)+1)) * hq
def aEnd {n : ℕ} (i : Fin n) : Zas := if i.val = 0 then -2 else 1
theorem ZmF {n : ℕ} (hn : 1 ≤ n) : (∏ i : Fin n, aEnd i) = -2 := by
  let a : Fin n := ⟨0, by omega⟩
  have ha (i : Fin n) : i.val = 0 ↔ i = a := by rw [Fin.ext_iff]
  simp [aEnd, ha]
theorem ZmG {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (hd : 0 < rowGap .typeA n)
    (i j : Fin n) :
    let d := rowGap .typeA n
    let M := Zaa k+n
    let s := scale d
    let h := Zlp .typeA (by simpa [ZkC] using hn)
      (show 0 < s by unfold s scale d; omega) k i j
    aEnd j * aTop k hn hd j i = ZmC d M j.val * ZmD d n (Zlb k i) *
      Zca (Zlo .typeA s k i j) h.1 h.2 := by
  let d := rowGap .typeA n
  let M := Zaa k+n
  have hdn : d+1 = 2*n := ZlI hn
  have hj : j.val < d := by omega
  let H := 2*(dOmit k i.val : ℤ)+1
  let h := Zlp .typeA (by simpa [ZkC] using hn)
      (show 0 < scale d by unfold scale d; omega) k i j
  let F : Zls ℤ := ⟨Zlo .typeA (scale d) k i j, h.1, h.2⟩
  let c := ZmC d M j.val * ZmD d n (Zlb k i)
  change _ = c * F.hsum
  rw [ZmB (j := j.val) hd H F c (ZmE k hn i j),
    ZmA _ hd (show 0 < M by unfold M; omega) hj]
  simp only [aTop, Matrix.of_apply, aEnd, H, M]
  by_cases h0 : j.val = 0
  · simp [h0]
  · simp [h0, Nat.pos_of_ne_zero h0, j.isLt]
def ZmH {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) (i : Fin n) :=
  qInt 1 (24*(d : ℤ)*Zlb k i*i.val)
theorem ZmI {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 1 ≤ n) (hd : 0 < rowGap .typeA n) :
    let d := rowGap .typeA n
    let s := scale d
    (-2) * (aTop k hn hd).det =
      (∏ j : Fin n, ZmC d (Zaa k+n) j.val) * (∏ i : Fin n, ZmH k d i) *
      Zlq (s := s) .typeA (by simpa [ZkC] using hn) (by unfold s scale; omega) k := by
  let d := rowGap .typeA n
  let s := scale d
  have hr : ZkC .typeA n := by simpa [ZkC] using hn
  have hs : 0 < s := by unfold s scale d; omega
  let A := Matrix.of fun i j : Fin n => Zca (Zlo .typeA s k i j)
    (Zlp .typeA hr hs k i j).1 (Zlp .typeA hr hs k i j).2
  let v (j : Fin n) := ZmC d (Zaa k+n) j.val
  let w (i : Fin n) := ZmD d n (Zlb k i)
  let z (i : Fin n) := qRat s (Zld .typeA k i * (n-i.val-1 : ℕ))
  have hw (i : Fin n) : w i = ZmH k d i * z i := by
    have he : ((n-i.val-1 : ℕ) : ℤ) = (n : ℤ)-i.val-1 := by omega
    unfold w ZmD ZmH z s Zld
    rw [if_neg (show Family.typeA ≠ .typeD by decide), sub_zero, show ((n-i.val-1 : ℕ) : ℚ) = (((n-i.val-1 : ℕ) : ℤ) : ℚ) by simp, qRat_A, ← Zau, he]
    congr 1
    ring
  have he : (Matrix.of fun i j => aEnd i * aTop k hn hd i j) =
      Matrix.of fun i j => v i * (w j * A.transpose i j) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply, Matrix.of_apply, ← mul_assoc]
    exact ZmG k hn hd j i
  change _ = (∏ j, v j) * (∏ i, ZmH k d i) * ((∏ i, z i) * A.det)
  rw [← ZmF hn, ← Matrix.det_mul_column, he]
  refine (Matrix.det_mul_column v (Matrix.of fun i j => w j * A.transpose i j)).trans ?_
  rw [Matrix.det_mul_row, Matrix.det_transpose]
  simp_rw [hw]
  rw [Finset.prod_mul_distrib]
  ring
end TypeATop
section TypeABottom
open Polynomial
def aLead (j : ℕ) : Zas := if j = 0 then 2 else 1
def aPoly (s : ℕ) : ℕ → Polynomial Zas
  | 0 => 1
  | 1 => X
  | j+2 => X * aPoly s (j+1) - C (qInt s 1 * aLead j) * aPoly s j
theorem ZmJ (s j : ℕ) : (aPoly s j).Monic ∧ (aPoly s j).natDegree = j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [aPoly]
  | one => simp [aPoly]
  | more j h g =>
    rw [aPoly]
    have hm := monic_X.mul g.1
    have he : (X * aPoly s (j+1)).natDegree = j+2 := by
      rw [natDegree_mul monic_X.ne_zero g.1.ne_zero, natDegree_X, g.2]
      omega
    have hl : (C (qInt s 1 * aLead j) * aPoly s j).natDegree < (X * aPoly s (j+1)).natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by rw [he, h.2]; omega)
    exact ⟨hm.sub_of_left (degree_lt_degree hl), (natDegree_sub_eq_left_of_natDegree_lt hl).trans he⟩
theorem ZmK (s j : ℕ) (x y : Zas) (h : x*y = qInt s 1) :
    aLead j * (aPoly s j).eval (x+y) = x^j + y^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [aPoly, aLead, one_add_one_eq_two]
  | one => simp [aPoly, aLead]
  | more j f g =>
    have hl (k : ℕ) : aLead (k+1) = 1 := if_neg (by omega)
    rw [hl, one_mul] at g
    rw [hl, one_mul, aPoly, eval_sub, eval_mul, eval_mul, eval_X, eval_C, g, mul_assoc (qInt s 1),
      f, ← h]
    ring
def aV (s n : ℕ) := ZeJ (fun i : Fin n => point s 1 i.val)
theorem ZmL {n d : ℕ} (hd : d+1 = 2*n) (M : ℕ) (i j : Fin n) :
    let s := scale d
    Zmq n d M i j = ZmC d M (n+i.val) * ((qInt s (-(n : ℤ)*j.val) * aLead j.val) *
      (aPoly s j.val).eval (point s 1 i.val)) := by
  let s := scale d
  let b : ℤ := n+(i.val : ℤ)
  let h : ℤ := 2*((M : ℤ)+j.val)+1
  have hd' : (d : ℤ) = 2*n-1 := by omega
  have hp : qInt s (-(i.val : ℤ)) * qInt s (1+i.val : ℕ) = qInt s 1 := by
    rw [← Zau]; congr 1; omega
  have he : Zmq n d M i j = ZlL d M h b + ZlL d M h (d-b) := by
    rw [Zmq, Matrix.of_apply]
    dsimp only
    split
    · have hb : b = d := by unfold b; omega
      rw [hb, sub_self, show ZlL d M h 0 = 1 by simp [ZlL, Zat], add_comm,
        ZlG (scale d)]
      unfold ZlL h scale
      congr 2
      push_cast
      ring
    · rfl
  dsimp only
  rw [he, point, mul_assoc (qInt _ _), ZmK s _ _ _ hp, Zax, Zax,
    mul_add (qInt _ _), mul_add (ZmC _ _ _)]
  simp only [ZmC, ZlL, ← Zau, s, ZlG (scale d), b, h]
  unfold scale
  congr 2 <;> push_cast <;> rw [hd'] <;> ring
theorem ZmM {n d : ℕ} (hn : 1 ≤ n) (hd : d+1 = 2*n) (M : ℕ) :
    let s := scale d
    (Zmq n d M).det = (∏ i : Fin n, ZmC d M (n+i.val)) *
      ((qInt s (∑ j : Fin n, -(n : ℤ)*j.val) * 2) * aV s n) := by
  let s := scale d
  let P (i : Fin n) := aPoly s i.val
  let v (i : Fin n) := point s 1 i.val
  let A := Matrix.of fun i j => (P j).eval (v i)
  let w (j : Fin n) := qInt s (-(n : ℤ)*j.val) * aLead j.val
  let r (i : Fin n) := ZmC d M (n+i.val)
  have ha : A.det = aV s n := by
    rw [show A.det = (Matrix.vandermonde v).det from
      (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v P
        (fun i => (ZmJ s i.val).2) (fun i => (ZmJ s i.val).1)).symm, Matrix.det_vandermonde]
    have he (i : Fin n) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
    simp only [he, aV, ZeJ, v]
  have hw : (∏ j, w j) = qInt s (∑ j : Fin n, -(n : ℤ)*j.val) * 2 := by
    have he (i : Fin n) : i.val = 0 ↔ i = ⟨0,hn⟩ := by rw [Fin.ext_iff]
    simp only [w, Finset.prod_mul_distrib, Zdi, aLead, he, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  have he : Zmq n d M = Matrix.of fun i j => r i * (w j * A i j) :=
    Matrix.ext (ZmL hd M)
  rw [he]
  refine (Matrix.det_mul_column r (Matrix.of fun i j => w j * A i j)).trans ?_
  rw [Matrix.det_mul_row, ha, hw]
end TypeABottom
section TypeAFactors
def dPack (s a m : ℕ) := ∏ i ∈ Finset.range m, Zcb s 1 (a+1+2*i)
def dUnit (s a i : ℕ) :=
  Zcb s (1+i) a * (1-qInt s (a+1+2*(i : ℤ)))
theorem ZmN (s a m : ℕ) :
    (∏ i : Fin m, dUnit s a i.val) * ZeJ (fun i : Fin m => point s (a+1) i.val) =
    qInt s (∑ i : Fin m, -(i.val : ℤ)*i.val) * dPack s a m := by
  induction m with
  | zero => simp [ZeJ, dPack, Zat]
  | succ m ih =>
    have he : dUnit s a m * (Zcb s 1 m * Zcb s (a+1+m : ℕ) m) =
        Zcb s 1 (a+1+2*m) := by
      rw [show a+1+2*m = m+a+m+1 by omega, Zcc, Zce,
        Zce, dUnit, show (1 : ℤ)+(m+a : ℕ) = (a+1+m : ℕ) by omega,
        show (1 : ℤ)+(m+a+m : ℕ) = a+1+2*(m : ℤ) by omega]
      ring
    rw [Fin.prod_univ_castSucc, ZeL, Fin.sum_univ_castSucc, Zau]
    simp only [Fin.val_castSucc, Fin.val_last, ZeU]
    rw [show dPack s a (m+1) = dPack s a m * Zcb s 1 (a+1+2*m) from Finset.prod_range_succ _ _,
      ← he]
    rw [mul_mul_mul_comm, ih]
    ring
def dDen (s d : ℕ) :=
  ∏ a : Fin d, ((1 - qInt s (a.val+1 : ℕ)) * (1 - qInt s (2*((a.val+1 : ℕ) : ℤ))))
theorem ZmO (s d : ℕ) :
    dDen s d * ZeJ (fun i : Fin d => point s 2 i.val) =
      qInt s (∑ i : Fin d, -(i.val : ℤ)*i.val) * dPack s 1 d := by
  rw [← ZmN]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [dUnit, Zcb, add_comm, mul_add]
theorem ZmP {R : Type*} [CommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∏ j ∈ Finset.range (2*m), f j) = ∏ i ∈ Finset.range m, (f (2*i) * f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih, mul_assoc]
theorem ZmQ {s : ℕ} (hs : 0 < s) (a : ℕ) :
    ZaG s a 2 * ZaG s (a+1) 2 = ZaG s a 1 := by
  have hp : ZaF s a 1 = ZaF s a 2 * ZaF s (a+1) 2 := by
    have h (m : ℕ) : ZaE s a 1 (2*m) =
        ZaE s a 2 m * ZaE s (a+1) 2 m := by
      unfold ZaE
      rw [ZmP, Finset.prod_mul_distrib]
      simp only [one_mul, show ∀ i, a+(2*i+1) = a+1+2*i by intro i; omega]
    apply PowerSeries.ext
    intro l
    rw [← ZaI hs (by decide) (show l+1 ≤ 2*(l+1) by omega), h,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [ZaI hs (by decide) (by omega), ZaI hs (by decide) (by omega)]
  unfold ZaG
  rw [hp, map_mul]
theorem ZmR {s : ℕ} (hs : 0 < s) (m : ℕ) :
    Zcb s 1 m * ZaG s (1+m) 1 = ZaG s 1 1 := by
  induction m with
  | zero => simp [Zcb]
  | succ m ih =>
    rw [Zcc, mul_assoc, ← ih]
    congr 1
    rw [ZaK (a := 1+m) hs (by decide)]
    simp [add_assoc]
theorem aV_eq (s m : ℕ) :
    aV s (m+1) = qInt s (∑ i : Fin (m+1), -(i.val : ℤ)*i.val) * dPack s 1 m := by
  induction m with
  | zero =>
    have he : (Finset.univ : Finset (Fin 1)).filter ((0 : Fin 1) < ·) = ∅ := by
      ext i
      simp [show i = 0 by omega]
    rw [aV, ZeJ, Fin.prod_univ_succ]
    simp [he, dPack, Zat]
  | succ m ih =>
    unfold aV at *
    rw [ZeL, Fin.sum_univ_castSucc, Zau]
    simp only [Fin.val_castSucc, Fin.val_last, ZeU]
    rw [ih, show dPack s 1 (m+1) = dPack s 1 m * Zcb s 1 (1+1+2*m) from Finset.prod_range_succ _ _,
      show 1+1+2*m = (m+1)+(m+1) by omega, Zce s 1 (m+1) (m+1),
      show (1 : ℤ)+(m+1 : ℕ) = (1+(m+1) : ℕ) by omega]
    ring
theorem ZmS {s d n : ℕ} (hs : 0 < s) (hd : d+1=2*n) :
    dPack s 1 d = dPack s 1 (n-1) * ZaG s 1 1 ^ n * ZeP d s 2 := by
  let f (a : ℕ) := ZaG s (2+d+a) 2
  have he : ZeP d s 2 = (∏ a ∈ Finset.range (2*n), f a)⁻¹ := by
    simp [ZeP, f, hd]
  have hz : (∏ a ∈ Finset.range (2*n), f a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => ZaL hs (by omega)
  have hx (i : ℕ) : Zcb s 1 (1+1+2*((n-1)+i)) * (f (2*i) * f (2*i+1)) = ZaG s 1 1 := by
    unfold f
    rw [← Nat.add_assoc _ (2*i) 1, ZmQ hs,
      show 2+d+2*i = 1+(1+1+2*((n-1)+i)) by omega, ZmR hs]
  have hsplit : dPack s 1 d = dPack s 1 (n-1) *
      ∏ i ∈ Finset.range n, Zcb s 1 (1+1+2*((n-1)+i)) := by
    unfold dPack
    rw [show d = (n-1)+n by omega, Finset.prod_range_add]
  rw [he, ← div_eq_mul_inv, eq_div_iff hz, ZmP, hsplit, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hx, Finset.prod_const, Finset.card_range]
end TypeAFactors
section TypeAFinish
def aSq (m : ℕ) : ℤ := ∑ i : Fin m, -(i.val : ℤ)*i.val
theorem ZmT (m : ℕ) : 6 * aSq m = -(m : ℤ)*(m-1)*(2*m-1) := by
  induction m with
  | zero => simp [aSq]
  | succ m ih =>
    unfold aSq at *
    rw [Fin.sum_univ_castSucc, mul_add, Fin.val_last]
    simp only [Fin.val_castSucc, ih]
    push_cast
    ring
theorem ZmU {n : ℕ} (k : Fin (n+1) → ℕ) :
    (∑ i : Fin n, (Zlb k i : ℤ)*i.val) + (∑ i : Fin n, -(n : ℤ)*i.val) =
      (∑ j : Fin (n+1), (j.val.choose 2 : ℤ)*k j) + aSq n := by
  have h (j : Fin (n+1)) : (∑ i : Fin n, if i.val < j.val then i.val else 0) = j.val.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < j.val then i else 0), ← Finset.sum_filter]
    have hr : (Finset.range n).filter (fun i => i < j.val) = Finset.range j.val := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hr, Finset.sum_range_id, Nat.choose_two_right]
  have he (i : Fin n) : (Zlb k i : ℤ)*i.val + -(n : ℤ)*i.val =
      (∑ j : Fin (n+1), ((if i.val < j.val then i.val else 0 : ℕ) : ℤ)*k j) + -(i.val : ℤ)*i.val := by
    simp only [Zlb, Nat.cast_add, Nat.cast_sub i.isLt.le, add_mul, Nat.cast_sum, Finset.sum_mul]
    have hx (j : Fin (n+1)) :
        ((if i.val < j.val then k j else 0 : ℕ) : ℤ)*i.val =
        ((if i.val < j.val then i.val else 0 : ℕ) : ℤ)*k j := by split <;> simp [mul_comm]
    simp_rw [hx]
    ring
  rw [← Finset.sum_add_distrib]
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Nat.cast_sum, h, aSq]
theorem ZmV {n d : ℕ} (k : Fin (n+1) → ℕ) (hd : d+1 = 2*n) :
    Zmj k d + (∑ i : Fin n, (Zlb k i : ℤ)*i.val) +
      (1-((Zaa k+n : ℕ) : ℤ))*((d.choose 2 : ℤ)+d) +
      (∑ i : Fin n, -(n : ℤ)*i.val) + aSq n = aSq d := by
  have hD : (d : ℤ) = 2*n-1 := by omega
  have h := ZdO d
  have e := ZmT d
  rw [hD] at h e
  unfold Zmj
  rw [Nat.cast_add, hD]
  apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
  linear_combination 6*(ZmU k) + 3*(2-(n : ℤ))*h + 2*ZmT n - e
theorem ZmW {d n : ℕ} (hd : d+1 = 2*n) (M : ℕ) :
    (∏ i : Fin d, ZlC d M (i.val+1)) *
      ((∏ i : Fin n, ZmC d M i.val) * ∏ i : Fin n, ZmC d M (n+i.val)) =
      qInt (scale d) ((1-(M : ℤ))*((d.choose 2 : ℤ)+d)) / dDen (scale d) d := by
  have he (m : ℕ) (hm : m = n+n) : (∏ i : Fin m, ZmC d M i.val) =
      (∏ i : Fin n, ZmC d M i.val) * ∏ i : Fin n, ZmC d M (n+i.val) := by
    subst m
    exact Zko (fun i : Fin (n+n) => ZmC d M i.val)
  rw [← he (d+1) (by omega), Fin.prod_univ_succ, Fin.val_zero, show ZmC d M 0 = 1 by simp [ZmC, Zat],
    one_mul, ← Finset.prod_mul_distrib]
  have h (i : Fin d) : ZlC d M (i.val+1) * ZmC d M i.succ.val =
      qInt (scale d) ((1-(M : ℤ))*(i.val+1 : ℕ)) /
        ((1 - qInt (scale d) (i.val+1 : ℕ)) * (1 - qInt (scale d) (2*((i.val+1 : ℕ) : ℤ)))) := by
    rw [ZlC, ZmC, Fin.val_succ, div_mul_eq_mul_div, ← Zau,
      ZlG (scale d) ((1-(M : ℤ))*(i.val+1 : ℕ))]
    congr 2
    unfold scale
    push_cast
    ring
  simp_rw [h]
  rw [Finset.prod_div_distrib, Zdi, ← Finset.mul_sum]
  have hs : (∑ i : Fin d, ((i.val+1 : ℕ) : ℤ)) = (d.choose 2 : ℤ)+d := by
    rw [← Nat.cast_sum, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i : ℕ => i),
      Finset.sum_range_id, Nat.choose_two_right]
    simp
  rw [hs]
  rfl
theorem ZmX {d n : ℕ} (k : Fin (n+1) → ℕ) (hd : d+1 = 2*n) (hs : 0 < scale d) :
    let M := Zaa k+n
    let s := scale d
    qInt s (Zmj k d) * (∏ i : Fin n, ZmH k d i) *
      ((∏ i : Fin d, ZlC d M (i.val+1)) *
        ((∏ i : Fin n, ZmC d M i.val) * ∏ i : Fin n, ZmC d M (n+i.val))) *
      qInt s (∑ j : Fin n, -(n : ℤ)*j.val) * aV s n * ZeR d s 2 * ZaG s 1 1 ^ n = 1 := by
  intro M s
  let u := ∑ i : Fin n, (Zlb k i : ℤ)*i.val
  let v := (1-(M : ℤ))*((d.choose 2 : ℤ)+d)
  let w := ∑ j : Fin n, -(n : ℤ)*j.val
  let V := ZeJ (fun i : Fin d => point s 2 i.val)
  have hu : (∏ i : Fin n, ZmH k d i) = qInt s u := by
    rw [← Zdi]
    apply Finset.prod_congr rfl
    intro i _
    unfold ZmH s
    rw [ZlG (scale d)]
    unfold scale
    congr 1
    push_cast
    ring
  have hv : aV s n = qInt s (aSq n) * dPack s 1 (n-1) := by
    cases n with
    | zero => omega
    | succ m => exact aV_eq s m
  have hz : dDen s d * V ≠ 0 := by
    apply mul_ne_zero _ (ZeT hs (by decide))
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (Zaz hs (by omega)) (Zaz hs (by omega))
  rw [ZmW hd M, hu, hv, ZeR]
  calc
    _ = (qInt s (Zmj k d + u + v + w + aSq n) *
        (dPack s 1 (n-1) * ZaG s 1 1 ^ n * ZeP d s 2)) / (dDen s d * V) := by
      simp only [Zau, div_eq_mul_inv, mul_inv_rev, u, v, w, V, s]
      ring
    _ = 1 := by
      apply (div_eq_iff hz).mpr
      rw [one_mul, ← ZmS hs hd, ZmV k hd]
      exact (ZmO s d).symm
theorem bilateral_reduction_A {n : ℕ} (hn : 1 ≤ n) (k : Fin (n+1) → ℕ) (hd : 0 < rowGap .typeA n) :
    let s := scale (rowGap .typeA n)
    ZaN s (Zaq .typeA k) * (Zlr .typeA * Zlg .typeA s n) =
      Zlq (s := s) .typeA (by simpa [ZkC] using hn) (by unfold s scale; omega) k := by
  let d := rowGap .typeA n
  let M := Zaa k+n
  let s := scale d
  have hdn := ZlI hn
  have hs : 0 < s := by unfold s scale d; omega
  let A := Zlq (s := s) .typeA (by simpa [ZkC] using hn) hs k
  let T := ∏ i : Fin n, ZmC d M i.val
  let B := ∏ i : Fin n, ZmC d M (n+i.val)
  let U := ∏ i : Fin n, ZmH k d i
  let G := ∏ i : Fin d, ZlC d M (i.val+1)
  let W := qInt s (∑ j : Fin n, -(n : ℤ)*j.val)
  let P := ZaG s 1 1 ^ n
  let Q := qInt s (Zmj k d)
  change ZaN s (Zaq .typeA k) * (2 * P) = A
  rw [mul_left_comm, ← mul_assoc, Zmo k hn hd, Zms k hn hd, ZmM hn hdn M]
  have ht : (-2) * (aTop k hn hd).det = T * U * A := ZmI k hn hd
  have hc : Q * U * (G * (T * B)) * W * aV s n * ZeR d s 2 * P = 1 := ZmX k hdn hs
  change Q * ZeR d s 2 * G * (-((aTop k hn hd).det * (B * (W * 2 * aV s n)))) * P = A
  linear_combination Q * ZeR d s 2 * G * B * W * aV s n * P * ht + A * hc
end TypeAFinish
section TypeACoefficients
open OMA.S_arxiv_2404_03851 (pochhammer theta height productSide)
open PowerSeries (coeff expand X invOfUnit)
def ZmY (d : ℕ) := Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ) ^ (d + 1)})
theorem ZmZ {d : ℕ} {f g : PowerSeries ℚ} :
    ZmY d f = ZmY d g ↔ ∀ i ≤ d, coeff i f = coeff i g := by
  simp only [ZmY, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff, Nat.lt_succ_iff, map_sub, sub_eq_zero]
theorem Zna {s m : ℕ} (hs : 0 < s) (hm : 0 < m) (N a : ℕ) :
    ZmY (s * N) (ZaF s a m) =
      ZmY (s * N) (expand s hs.ne' (pochhammer N a m)) := by
  apply ZmZ.mpr
  intro i hi
  have he : ZaE s a m (i + 1) = expand s hs.ne' (pochhammer i a m) := by
    simp only [ZaE, pochhammer, map_prod, map_sub, map_one, map_pow,
      PowerSeries.expand_X, pow_mul]
  rw [← ZaI hs hm (le_refl (i + 1)), he, PowerSeries.coeff_expand,
    PowerSeries.coeff_expand]
  have hi' : i / s ≤ N := by
    rw [Nat.mul_comm] at hi
    rw [Nat.div_le_iff_le_mul hs]
    omega
  have hstable (d : ℕ) (hd : i / s ≤ d) : coeff (i / s) (pochhammer d a m) =
      coeff (i / s) (ZaF 1 a m) := by
    simpa only [ZaE, one_mul, pochhammer] using
      ZaI (s := 1) (a := a) one_pos hm (Nat.succ_le_succ hd)
  rw [hstable i (Nat.div_le_self _ _), hstable N hi']
theorem Znb {n : ℕ} (hn : 0 < n) (k : Fin (n + 1) → ℕ) (N : ℕ)
    (h : let s := scale (rowGap .typeA n)
         ZaN s (Zaq .typeA k) * Zlg .typeA s n =
           Zlf .typeA s k) :
    (Nat.card {f : OMA.S_arxiv_2404_03851.Frequencies n N //
         OMA.S_arxiv_2404_03851.IsAdmissible k f} : ℚ) =
      PowerSeries.coeff N (OMA.S_arxiv_2404_03851.productSide N k) := by
  let s := scale (rowGap .typeA n)
  have hs : 0 < s := by simp [s, scale, rowGap]; omega
  let m := Zlc .typeA k
  have hm : 0 < m := by simp [m, Zlc]
  let W : PowerSeries ℚ := PowerSeries.mk fun i =>
    if s ∣ i then (Zaq .typeA k (i / s) : ℚ) else 0
  let T := fun a => ZaF s a m * ZaF s (m - a) m
  have h' : W * ZaF s 1 1 ^ n =
      ZaF s m m ^ n * (∏ i, T (height k i)) *
      Zle (fun i j => T (height k i - height k j) * T (height k i + height k j)) := by
    apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
    simp only [Zle, T, map_mul, map_pow, map_prod]
    simpa only [Zlg, Zlf, if_true,
      show Family.typeA ≠ .typeD by decide, if_false, Nat.sub_zero, Zle,
      ZaM, ZaG, ZaN, Zlb, height, W, s, m] using h
  let Q := ZmY (s * N)
  let E := expand (R := ℚ) s hs.ne'
  have ht (a : ℕ) : Q (T a) = Q (E (theta N a m)) := by
    simp only [T, theta, map_mul, Q, E, Zna hs hm]
  have he := congrArg Q h'
  simp only [Zle, map_mul, map_pow, map_prod, ht] at he
  rw [Zna hs hm N m, Zna hs one_pos N 1] at he
  have hunit : pochhammer N 1 1 * invOfUnit (pochhammer N 1 1) 1 = 1 := by
    apply PowerSeries.mul_invOfUnit
    simp [pochhammer, map_prod]
  have hcancel : Q (E (pochhammer N 1 1)) ^ n *
      Q (E (invOfUnit (pochhammer N 1 1) 1)) ^ n = 1 := by
    rw [← mul_pow, ← map_mul, ← map_mul, hunit, map_one, map_one, one_pow]
  have hQ : Q W = Q (E (productSide N k)) := by
    have hm' : 2 * (∑ i, k i) + 2 * n + 1 = m := by simp [m, Zlc, Zaa, Nat.add_comm]
    simp only [productSide, hm', map_mul, map_pow, map_prod, mul_pow]
    rw [← mul_one (Q W), ← hcancel, ← mul_assoc, he]
    ring
  have hc := ZmZ.mp hQ _ le_rfl
  rw [Zar hn]
  simpa only [W, E, PowerSeries.coeff_mk, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hs,
    PowerSeries.coeff_expand_mul] using hc
end TypeACoefficients
theorem Znc (k : Fin (0 + 1) → ℕ) (N : ℕ) :
    (Nat.card {f : OMA.S_arxiv_2404_03851.Frequencies 0 N //
         OMA.S_arxiv_2404_03851.IsAdmissible k f} : ℚ) =
      PowerSeries.coeff N (OMA.S_arxiv_2404_03851.productSide N k) := by
  have hAdm (f : OMA.S_arxiv_2404_03851.Frequencies 0 N) :
      OMA.S_arxiv_2404_03851.IsAdmissible k f ↔ N = 0 := by
    refine ⟨fun h => by simpa using h.1.symm, fun h => ⟨by simp [h], ?_⟩⟩
    intro p _ _
    simp
  by_cases h : N = 0
  · let : Unique {f : OMA.S_arxiv_2404_03851.Frequencies 0 N // OMA.S_arxiv_2404_03851.IsAdmissible k f} :=
      ⟨⟨fun r => Fin.elim0 r, (hAdm _).2 h⟩, fun f => Subtype.ext (funext fun r => Fin.elim0 r)⟩
    simp [OMA.S_arxiv_2404_03851.productSide, h, PowerSeries.coeff_one]
  · let : IsEmpty {f : OMA.S_arxiv_2404_03851.Frequencies 0 N // OMA.S_arxiv_2404_03851.IsAdmissible k f} :=
      ⟨fun f => h ((hAdm f.1).1 f.2)⟩
    simp [OMA.S_arxiv_2404_03851.productSide, h, PowerSeries.coeff_one]
theorem Znd
    (evalA : ∀ {n : ℕ} (hn : ZkC .typeA n) (k : Fin (n+1) → ℕ)
      (hd : 0 < rowGap .typeA n), let s := scale (rowGap .typeA n)
      Zlq (s := s) .typeA hn (by unfold s scale; omega) k =
        Zlr .typeA * Zlf .typeA s k) :
    ∀ (n : ℕ) (k : Fin (n + 1) → ℕ) (d : ℕ),
      (Nat.card {f : OMA.S_arxiv_2404_03851.Frequencies n d //
        OMA.S_arxiv_2404_03851.IsAdmissible k f} : ℚ) =
        PowerSeries.coeff d (OMA.S_arxiv_2404_03851.productSide d k) := by
  intro n k N
  cases n with
  | zero => exact Znc k N
  | succ n =>
    have hn : 1 ≤ n+1 := Nat.succ_pos _
    have hd : 0 < rowGap .typeA (n+1) := by have := ZlI hn; omega
    apply Znb hn k N
    have e := (bilateral_reduction_A hn k hd).trans (evalA (by simpa [ZkC] using hn) k hd)
    rw [mul_left_comm] at e
    have nz (x : ℚ) (h : x ≠ 0) : (HahnSeries.C x : Zas) ≠ 0 := by
      intro hx
      apply h
      have hcoeff := congrArg (fun f : Zas => f.coeff 0) hx
      change (HahnSeries.single (0 : ℤ) x).coeff 0 = (0 : Zas).coeff 0 at hcoeff
      simpa only [HahnSeries.coeff_single_same, HahnSeries.coeff_zero] using hcoeff
    have h2 : Zlr .typeA ≠ 0 := by simpa [Zlr] using nz 2 (by norm_num)
    exact mul_left_cancel₀ h2 e
theorem Zne {d n : ℕ} (hd : 0 < d) (j : Fin n) (m : ℤ) :
    {r : ℤ | Zlh d j r = m}.Finite := by
  let B := 2 * m + ((j.val : ℤ) + 1)^2 + 1
  apply (Set.finite_Icc (-B) B).subset
  intro r hr
  change Zlh d j r = m at hr
  apply abs_le.mp
  have hh := Zlk hd j r 0
  simpa only [B, zero_add, mul_zero, one_mul, hr] using hh
abbrev Znf (n : ℕ) := AddMonoidAlgebra ℚ (Fin n → ℤ)
instance laurentCoeff_isDomain (n : ℕ) : IsDomain (Znf n) := by
  unfold Znf
  infer_instance
def Zng {n : ℕ} (e : Fin n → ℤ) : Znf n := AddMonoidAlgebra.single e 1
theorem Znh (n : ℕ) : Zng (0 : Fin n → ℤ) = 1 := rfl
theorem Zni {n : ℕ} (e f : Fin n → ℤ) :
    Zng (e + f) = Zng e * Zng f := by
  simp [Zng]
def Znj {n : ℕ} (i : Fin n) (v : Fin n → ℤ) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun e := e - e i • v
  map_zero' := by simp
  map_add' e f := by
    funext j
    simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]
    ring
def Znk {n : ℕ} (i : Fin n) (v : Fin n → ℤ) : Znf n →ₐ[ℚ] Znf n :=
  AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (Znj i v)
theorem Znl {n : ℕ} (i : Fin n) (v e : Fin n → ℤ) (c : ℚ) :
    Znk i v (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (Znj i v e) c := by
  simp [Znk, AddMonoidAlgebra.mapDomainAlgHom_apply]
theorem Znm {n : ℕ} (v : Fin n → ℤ) (m : ℤ) :
    Zng v - 1 ∣ Zng (m • v) - 1 := by
  have step (a b : Fin n → ℤ) (ha : Zng v - 1 ∣ Zng a - 1)
      (hb : Zng v - 1 ∣ Zng b - 1) :
      Zng v - 1 ∣ Zng (a + b) - 1 := by
    rw [Zni, show Zng a * Zng b - 1 =
        (Zng a - 1) * Zng b + (Zng b - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) hb
  have hneg : Zng v - 1 ∣ Zng (-v) - 1 := by
    refine ⟨-Zng (-v), ?_⟩
    have hprod : Zng v * Zng (-v) = 1 := by
      rw [← Zni, add_neg_cancel, Znh]
    rw [mul_neg, sub_mul, hprod, one_mul, neg_sub]
  induction m using Int.induction_on with
  | zero => simp [Znh]
  | succ i ih =>
    simp only [add_zsmul, one_zsmul]
    exact step _ _ ih dvd_rfl
  | pred i ih =>
    rw [show (-(i : ℤ) - 1) • v = (-(i : ℤ)) • v + -v by rw [sub_zsmul, one_zsmul]]
    exact step _ _ ih hneg
theorem Znn {n : ℕ} (i : Fin n) (v : Fin n → ℤ)
    (f : Znf n) (hf : Znk i v f = 0) : 1 - Zng v ∣ f := by
  suffices h : Zng v - 1 ∣ f - Znk i v f from by
    rw [hf, sub_zero] at h
    simpa only [neg_sub] using h.neg_left
  clear hf
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | single e c =>
    rw [Znl]
    have he : Znj i v e + e i • v = e := sub_add_cancel _ _
    rw [← show AddMonoidAlgebra.single (Znj i v e) c * (Zng (e i • v) - 1) =
        AddMonoidAlgebra.single e c - AddMonoidAlgebra.single (Znj i v e) c by
      rw [mul_sub, mul_one, Zng, AddMonoidAlgebra.single_mul_single, he, mul_one]]
    exact dvd_mul_of_dvd_right (Znm v (e i)) _
theorem Zno (n : ℕ) :
    Function.Injective (@Zng n) := AddMonoidAlgebra.of_injective
theorem Znp {n : ℕ} (i : Fin n) (v w : Fin n → ℤ)
    (h : Znj i v w ≠ 0) : Znk i v (1 - Zng w) ≠ 0 := by
  rw [map_sub, map_one, Zng, Znl]
  change 1 - Zng (Znj i v w) ≠ 0
  intro he
  exact h (Zno n ((sub_eq_zero.mp he).symm))
theorem Znq {n : ℕ} {ι : Type} (S : Finset ι)
    (i : ι → Fin n) (v : ι → Fin n → ℤ) (f : Znf n)
    (hf : ∀ a ∈ S, Znk (i a) (v a) f = 0)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Znj (i a) (v a) (v b) ≠ 0) :
    (∏ a ∈ S, (1 - Zng (v a))) ∣ f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨g, hg⟩ := Znn (i a) (v a) f (hf a (Finset.mem_insert_self _ _))
    have hgzero (b : ι) (hb : b ∈ S) : Znk (i b) (v b) g = 0 := by
      have hzero := hf b (Finset.mem_insert_of_mem hb)
      rw [hg, map_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (Znp _ _ _
        (hsep b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self _ _)
          (fun h => ha (h ▸ hb))))
    obtain ⟨p, hp⟩ := ih g hgzero
      (fun b hb c hc => hsep b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
    exact ⟨p, by rw [Finset.prod_insert ha, hg, hp, mul_assoc]⟩
theorem Znr {R : Type} [CommRing R] (c : R) (f : PowerSeries R)
    (hf : ∀ i, c ∣ PowerSeries.coeff i f) : PowerSeries.C c ∣ f := by
  classical
  refine ⟨PowerSeries.mk fun i => (hf i).choose, ?_⟩
  ext i
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact (hf i).choose_spec
def xPower {n : ℕ} (i : Fin n) (e : ℤ) : Znf n := Zng (Pi.single i e)
def Zns {n : ℕ} (kind : Family) : PowerSeries (Znf n) :=
  let d := rowGap kind n
  let f : Matrix (Fin n) (Fin n) (PowerSeries (Znf n)) := fun i j =>
    PowerSeries.mk fun N => ∑ᶠ r : ℤ, if Zlh d j r = N then
      (algebraMap ℚ (Znf n) (Zln kind r)) *
      (xPower i (Zll d j r) + if kind = .typeA then -xPower i (1 - Zll d j r)
        else xPower i (-Zll d j r)) else 0
  (∏ i : Fin n, PowerSeries.C (xPower i ((n : ℤ) - i.val - 1))) * f.det
def Znt {R : Type} [CommRing R] (x xinv : R) : PowerSeries R :=
  ZaD (fun j => 1 - PowerSeries.C x * PowerSeries.X ^ j) *
  ZaD (fun j => 1 - PowerSeries.C xinv * PowerSeries.X ^ (j + 1))
def Znu (n : ℕ) (kind : Family) : PowerSeries (Znf n) :=
  (if kind = .typeA then ∏ i : Fin n, Znt (xPower i 1) (xPower i (-1)) else 1) *
    Zle (fun i j =>
      Znt (xPower i 1 * xPower j (-1)) (xPower i (-1) * xPower j 1) *
      Znt (xPower i 1 * xPower j 1) (xPower i (-1) * xPower j (-1)))
section GradedEval
abbrev Ex (n : ℕ) := Fin n → ℤ
abbrev PS (n : ℕ) := PowerSeries (Znf n)
abbrev LS (n : ℕ) := LaurentSeries (Znf n)
def grade {n : ℕ} (w : Ex n →+ ℤ) : Znf n →+* LS n :=
  AddMonoidAlgebra.liftNCRingHom (HahnSeries.C.comp AddMonoidAlgebra.singleZeroRingHom) {
    toFun e := HahnSeries.single (w e.toAdd) (Zng e.toAdd)
    map_one' := by change HahnSeries.single (w 0) (Zng 0) = 1; simp [Znh]
    map_mul' e f := by
      change HahnSeries.single (w (e.toAdd + f.toAdd)) (Zng (e.toAdd + f.toAdd)) = _
      rw [map_add, Zni, HahnSeries.single_mul_single] } (fun _ _ => Commute.all _ _)
theorem Znv {n : ℕ} (w : Ex n →+ ℤ) (e : Ex n) (c : ℚ) :
    grade w (AddMonoidAlgebra.single e c) = HahnSeries.single (w e) (AddMonoidAlgebra.single e c) := by
  rw [grade, AddMonoidAlgebra.liftNCRingHom_single]
  change HahnSeries.single (0 : ℤ) (AddMonoidAlgebra.single 0 c) *
    HahnSeries.single (w e) (AddMonoidAlgebra.single e 1) = _
  rw [HahnSeries.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
theorem Znw {n : ℕ} (w : Ex n →+ ℤ) (f : Znf n) (u : ℤ) (e : Ex n) :
    ((grade w f).coeff u).coeff e = if u = w e then f.coeff e else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single d c =>
    rw [Znv]
    by_cases h : d = e
    · subst d
      by_cases he : u = w e <;> simp [he, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single]
    · by_cases he : u = w d <;> simp [he, h, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
def tmono {n : ℕ} (u : ℤ) : LS n := HahnSeries.single u 1
def Znx {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f : PS n) (a : ℕ) : LS n :=
  tmono (m * a) * grade w (PowerSeries.coeff a f)
theorem Zny {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ)
    (f : PS n) (a : ℕ) (u : ℤ) (e : Ex n) :
    ((Znx m w f a).coeff u).coeff e =
      if u = m * a + w e then (PowerSeries.coeff a f).coeff e else 0 := by
  rw [Znx, tmono, HahnSeries.coeff_single_mul, one_mul, Znw]
  simp only [sub_eq_iff_eq_add, add_comm (w e)]
def Znz {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f : PS n) (B : ℤ) : Prop :=
  ∀ a : ℕ, (((a : ℤ) - B : ℤ) : WithTop ℤ) ≤ (Znx m w f a).orderTop
theorem ZnA {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f : PS n) (B : ℤ) :
    Znz m w f B ↔ ∀ a e, (PowerSeries.coeff a f).coeff e ≠ 0 →
      (a : ℤ) - B ≤ m * a + w e := by
  simp only [Znz, HahnSeries.le_orderTop_iff_forall, WithTop.coe_lt_coe]
  constructor
  · intro h a e he
    by_contra! hlt
    have hh := congrArg (fun z : Znf n => z.coeff e) (h a _ hlt)
    rw [Zny, if_pos rfl] at hh
    exact he hh
  · intro h a u hu
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro e
    change ((Znx m w f a).coeff u).coeff e = 0
    rw [Zny]
    split_ifs with he
    · by_contra hne
      exact (not_le_of_gt hu) (he ▸ h a e hne)
    · rfl
def ZnB {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (h : Znz m w f B) : HahnSeries.SummableFamily ℤ (Znf n) ℕ where
  toFun := Znx m w f
  isPWO_iUnion_support' := by
    refine BddBelow.isWF ⟨-B, fun u hu => ?_⟩ |>.isPWO
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hu
    have hh := (h a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha)
    have hh' : (a : ℤ) - B ≤ u := WithTop.coe_le_coe.mp hh
    omega
  finite_co_support' u := by
    apply Set.Finite.to_subtype
    apply (Set.finite_Iic (u + B).toNat).subset
    intro a ha
    have hh := (h a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha)
    have hh' : (a : ℤ) - B ≤ u := WithTop.coe_le_coe.mp hh
    change a ≤ (u + B).toNat
    omega
def ZnC {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (h : Znz m w f B) : LS n := (ZnB h).hsum
def ZnD {n : ℕ} (e : Ex n) : Znf n →+ ℚ where
  toFun f := f.coeff e
  map_zero' := rfl
  map_add' _ _ := by simp
theorem ZnE {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (h : Znz m w f B) (a : ℤ) (e : Ex n) (hm : m ≠ 0) :
    ((ZnC h).coeff (m * a + w e)).coeff e =
      if a < 0 then 0 else (PowerSeries.coeff a.toNat f).coeff e := by
  let u := m * a + w e
  let S := insert a.toNat ((ZnB h).finite_co_support u).toFinset
  have hS : {b : ℕ | (ZnB h b).coeff u ≠ 0} ⊆ ↑S := by
    intro b hb
    apply Finset.mem_insert_of_mem
    exact ((ZnB h).finite_co_support u).mem_toFinset.mpr hb
  change ZnD e ((ZnB h).hsum.coeff u) = _
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hS, map_sum]
  change (∑ b ∈ S, ((Znx m w f b).coeff u).coeff e) = _
  simp_rw [Zny]
  have hb (b : ℕ) : u = m * b + w e ↔ a = b := by
    simp only [u, add_left_inj]
    exact ⟨mul_left_cancel₀ hm, congrArg (m * ·)⟩
  simp_rw [hb]
  split_ifs with ha
  · apply Finset.sum_eq_zero
    intro b _
    exact if_neg (by omega)
  · rw [Finset.sum_eq_single a.toNat, if_pos (Int.toNat_of_nonneg (by omega)).symm]
    · intro b _ hb
      exact if_neg fun he => hb (by omega)
    · intro hs
      exact (hs (Finset.mem_insert_self _ _)).elim
theorem ZnF {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C : ℤ}
    (hf : Znz m w f B) (hg : Znz m w g C)
    (hm : m ≠ 0) (h : ZnC hf = ZnC hg) : f = g := by
  apply PowerSeries.ext
  intro a
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  have hh := congrArg (fun z : LS n => (z.coeff (m * (a : ℤ) + w e)).coeff e) h
  simpa only [ZnE _ _ _ hm, if_neg (not_lt_of_ge (Int.natCast_nonneg a)),
    Int.toNat_natCast] using hh
def ZnG {n : ℕ} (i : Fin n) (sgn : ℤ) : Ex n →+ ℤ where
  toFun e := sgn * e i
  map_add' e f := by simp only [Pi.add_apply, mul_add]
  map_zero' := mul_zero _
theorem ZnH {n : ℕ} (f : PS n)
    (h : ∀ i : Fin n, ∃ B C, ∃ hm : Znz 2 (ZnG i (-1)) f B,
      ∃ hp : Znz 2 (ZnG i 1) f C, ZnC hm = ZnC hp) :
    ∃ s : PowerSeries ℚ, f = PowerSeries.map (algebraMap ℚ (Znf n)) s := by
  have hz : ∀ e : Ex n, e ≠ 0 → ∀ a, (PowerSeries.coeff a f).coeff e = 0 := by
    intro e he a
    by_contra ha
    have hex : ∃ a, (PowerSeries.coeff a f).coeff e ≠ 0 := ⟨a, ha⟩
    let k := Nat.find hex
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! hn
      exact he (funext hn)
    obtain ⟨B, C, hm, hp, hmp⟩ := h i
    let v (b : ℤ) := if b < 0 then 0 else (PowerSeries.coeff b.toNat f).coeff e
    have hv₀ : v k ≠ 0 := by simpa [v] using Nat.find_spec hex
    have hv_lt (b : ℤ) (hb : b < k) : v b = 0 := by
      unfold v
      split_ifs with hneg
      · rfl
      · by_contra hne
        have := Nat.find_min' hex (m := b.toNat) hne
        omega
    have hv (b : ℤ) : v b = v (b - e i) := by
      have heq := congrArg (fun z : LS n => (z.coeff (2 * b + ZnG i (-1) e)).coeff e) hmp
      rw [ZnE hm b e (by decide)] at heq
      have hu : 2 * b + ZnG i (-1) e = 2 * (b - e i) + ZnG i 1 e := by
        change 2 * b + (-1) * e i = 2 * (b - e i) + 1 * e i
        ring
      rw [hu, ZnE hp _ _ (by decide)] at heq
      exact heq
    apply hv₀
    rcases lt_or_gt_of_ne hi with hi | hi
    · have hstep := hv ((k : ℤ) + e i)
      rw [add_sub_cancel_right] at hstep
      exact hstep.symm.trans (hv_lt _ (by omega))
    · exact (hv k).trans (hv_lt _ (by omega))
  refine ⟨PowerSeries.mk fun a => (PowerSeries.coeff a f).coeff 0, ?_⟩
  apply PowerSeries.ext
  intro a
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  change (PowerSeries.coeff a f).coeff e =
    (AddMonoidAlgebra.single 0 ((PowerSeries.coeff a f).coeff 0)).coeff e
  by_cases he : e = 0
  · subst e; simp
  · simp [hz e he a, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, he, Ne.symm he]
theorem ZnI {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f g : PS n) (a : ℕ) :
    Znx m w (f * g) a = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a,
      Znx m w f p.1 * Znx m w g p.2 := by
  simp only [Znx, PowerSeries.coeff_mul, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have he : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have ht : tmono (n := n) (m * a) = tmono (m * p.1) * tmono (m * p.2) := by
    rw [tmono, tmono, tmono, HahnSeries.single_mul_single, one_mul, ← mul_add, ← Nat.cast_add, he]
  rw [ht, map_mul]
  ring
theorem ZnJ {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C : ℤ}
    (hf : Znz m w f B) (hg : Znz m w g C) (a b : ℕ) :
    ((((a : ℤ) + b - (B + C)) : ℤ) : WithTop ℤ) ≤
      (Znx m w f a * Znx m w g b).orderTop := by
  rw [show (a : ℤ) + b - (B + C) = ((a : ℤ) - B) + ((b : ℤ) - C) by ring, WithTop.coe_add]
  exact (add_le_add (hf a) (hg b)).trans HahnSeries.orderTop_add_le_mul
theorem ZnK {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C : ℤ}
    (hf : Znz m w f B) (hg : Znz m w g C) :
    Znz m w (f * g) (B + C) := by
  intro a
  rw [HahnSeries.le_orderTop_iff_forall, ZnI]
  intro u hu
  rw [HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro p hp
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hh := ZnJ hf hg p.1 p.2
  rw [← Nat.cast_add, he] at hh
  exact hu.trans_le hh
theorem ZnL {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C D : ℤ}
    (hf : Znz m w f B) (hg : Znz m w g C)
    (hh : Znz m w (f * g) D) : ZnC hh = ZnC hf * ZnC hg := by
  have he : ZnC hh = ZnC (ZnK hf hg) := rfl
  rw [he]
  unfold ZnC
  rw [← HahnSeries.SummableFamily.hsum_mul]
  apply HahnSeries.ext
  funext u
  let M := (u + B + C).toNat + 1
  let R := Finset.range M
  let S := (R ×ˢ R).filter (fun p => p.1 + p.2 < M)
  have hcut (a : ℕ) (ha : (((a : ℤ) - (B + C) : ℤ) : WithTop ℤ) ≤ u) : a ∈ R := by
    have ha' := WithTop.coe_le_coe.mp ha
    apply Finset.mem_range.mpr
    change a < (u + B + C).toNat + 1
    omega
  have hR : {a | ((ZnB (ZnK hf hg)) a).coeff u ≠ 0} ⊆ ↑R := by
    intro a ha
    exact hcut a ((ZnK hf hg a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha))
  have hS : {a | (((ZnB hf).mul (ZnB hg)) a).coeff u ≠ 0} ⊆ ↑S := by
    intro p hp
    have ho := (ZnJ hf hg p.1 p.2).trans (HahnSeries.orderTop_le_of_coeff_ne_zero hp)
    have hp' := hcut (p.1 + p.2) (by simpa only [Nat.cast_add] using ho)
    have hz : p.1 + p.2 < M := Finset.mem_range.mp hp'
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hz⟩
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hR,
    HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hS]
  change (∑ a ∈ R, (Znx m w (f * g) a).coeff u) =
    ∑ p ∈ S, (Znx m w f p.1 * Znx m w g p.2).coeff u
  simp_rw [ZnI, HahnSeries.coeff_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := R) (g := fun p => p.1 + p.2)
    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  ext p
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal, R, Finset.mem_range] at ha ⊢
  omega
theorem ZnM {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f g : PS n) (a : ℕ) :
    Znx m w (f + g) a = Znx m w f a + Znx m w g a := by
  simp [Znx, mul_add]
theorem ZnN {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C : ℤ}
    (hf : Znz m w f B) (hg : Znz m w g C) :
    Znz m w (f + g) (max B C) := by
  intro a
  rw [ZnM]
  apply le_trans _ HahnSeries.min_orderTop_le_orderTop_add
  refine le_min ((WithTop.coe_le_coe.mpr ?_).trans (hf a)) ((WithTop.coe_le_coe.mpr ?_).trans (hg a))
  · omega
  · omega
theorem ZnO {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (hf : Znz m w f B) : Znz m w (-f) B := by
  intro a
  simpa [Znx] using hf a
theorem ZnP {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C D : ℤ}
    (hf : Znz m w f B) (hg : Znz m w g C) (hh : Znz m w (f + g) D) :
    ZnC hh = ZnC hf + ZnC hg := by
  unfold ZnC
  rw [← HahnSeries.SummableFamily.hsum_add]
  congr 1
  exact HahnSeries.SummableFamily.ext fun a => ZnM m w f g a
theorem ZnQ {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (a : ℕ) (c : Znf n) :
    ∃ B, Znz m w (PowerSeries.monomial a c) B := by
  let x := tmono (n := n) (m * a) * grade w c
  by_cases h : x = 0
  · refine ⟨0, fun b => ?_⟩
    by_cases hb : b = a
    · subst b; simp [Znx, show tmono (m * ↑a) * grade w c = 0 from h]
    · simp [Znx, PowerSeries.coeff_monomial, hb]
  · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr h)
    refine ⟨(a : ℤ) - v, fun b => ?_⟩
    by_cases hb : b = a
    · subst b
      simpa only [Znx, PowerSeries.coeff_monomial_same, sub_sub_cancel] using hv.le
    · simp [Znx, PowerSeries.coeff_monomial, hb]
theorem ZnR {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {a : ℕ} {c : Znf n}
    {B : ℤ} (h : Znz m w (PowerSeries.monomial a c) B) :
    ZnC h = tmono (m * a) * grade w c := by
  unfold ZnC
  rw [← HahnSeries.SummableFamily.hsum_single a (tmono (m * a) * grade w c)]
  congr 1
  apply HahnSeries.SummableFamily.ext
  intro b
  change Znx m w (PowerSeries.monomial a c) b =
    Pi.single (M := fun _ : ℕ => LS n) a (tmono (m * a) * grade w c) b
  by_cases hb : b = a
  · subst b; simp [Znx]
  · simp [Znx, PowerSeries.coeff_monomial, hb]
theorem ZnS {n : ℕ} (w : Ex n →+ ℤ) : Function.Injective (grade w) := by
  intro f g h
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  have he := congrArg (fun z : LS n => (z.coeff (w e)).coeff e) h
  simpa only [Znw, if_true] using he
theorem ZnT {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (c : Znf n) (hc : c ≠ 0) (h : Znz m w (PowerSeries.C c * f) B) :
    ∃ D, Znz m w f D := by
  have hgc : grade w c ≠ 0 := by
    rw [← map_zero (grade w)]
    exact (ZnS w).ne hc
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hgc)
  refine ⟨B + k, fun a => ?_⟩
  let v := Znx m w f a
  by_cases hv : v = 0
  · change _ ≤ v.orderTop
    simp [hv]
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hv)
    have he : Znx m w (PowerSeries.C c * f) a = grade w c * v := by
      simp only [Znx, PowerSeries.coeff_C_mul, map_mul, v]
      ring
    have hh := h a
    rw [he, HahnSeries.orderTop_mul, ← hk, ← hu, ← WithTop.coe_add, WithTop.coe_le_coe] at hh
    change _ ≤ v.orderTop
    rw [← hu, WithTop.coe_le_coe]
    omega
theorem ZnU {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {U f : PS n} {B : ℤ}
    (hU : Znz m w U 0) (hU0 : PowerSeries.coeff 0 U = 1)
    (h : Znz m w (U * f) B) : Znz m w f B := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [HahnSeries.le_orderTop_iff_forall]
    intro u hu
    have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (hu.trans_le (h a))
    rw [ZnI, HahnSeries.coeff_sum] at hz
    let S := Finset.HasAntidiagonal.antidiagonal a
    have hm : (0, a) ∈ S := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)
    have ht : Znx m w U 0 = 1 := by simp [Znx, hU0, tmono]
    have hsum : (∑ p ∈ S.erase (0, a), (Znx m w U p.1 * Znx m w f p.2).coeff u) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hn, hs⟩ := Finset.mem_erase.mp hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hs
      have hb : p.2 < a := by
        by_contra! hb
        apply hn
        ext <;> omega
      have hl := add_le_add (hU p.1) (ih p.2 hb)
      simp only [sub_zero, ← WithTop.coe_add] at hl
      rw [show (p.1 : ℤ) + ((p.2 : ℤ) - B) = (a : ℤ) - B by
        rw [← add_sub_assoc, ← Nat.cast_add, hsum]] at hl
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hu.trans_le (hl.trans HahnSeries.orderTop_add_le_mul))
    rw [← Finset.sum_erase_add _ _ hm, hsum, zero_add, ht, one_mul] at hz
    exact hz
theorem ZnV {n : ℕ} {F W U : PS n} {D : Znf n}
    (hD : D ≠ 0) (hF : PowerSeries.C D ∣ F) (hW : W = PowerSeries.C D * U)
    (hU0 : PowerSeries.coeff 0 U = 1) (hW0 : W ≠ 0)
    (hU : ∀ i : Fin n, Znz 2 (ZnG i (-1)) U 0 ∧
      Znz 2 (ZnG i 1) U 0)
    (hshift : ∀ i : Fin n, ∃ a b c d : ℤ,
      ∃ FL : Znz 2 (ZnG i (-1)) F a,
      ∃ FR : Znz 2 (ZnG i 1) F b,
      ∃ WL : Znz 2 (ZnG i (-1)) W c,
      ∃ WR : Znz 2 (ZnG i 1) W d,
      ∃ k : LS n, k ≠ 0 ∧ ZnC FR = k * ZnC FL ∧ ZnC WR = k * ZnC WL) :
    ∃ scalar : PowerSeries ℚ, F = PowerSeries.map (algebraMap ℚ (Znf n)) scalar * W := by
  obtain ⟨G, hg⟩ := hF
  let f := U.invOfUnit 1 * G
  have hf : U * f = G := by
    rw [show U * f = (U * U.invOfUnit 1) * G by simp [f, mul_assoc],
      PowerSeries.mul_invOfUnit _ _ (by simpa only [Units.val_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hU0), one_mul]
  have hF' : F = f * W := by rw [hW, hg, ← hf]; ring
  suffices hs : ∃ s, f = PowerSeries.map (algebraMap ℚ (Znf n)) s by
    obtain ⟨s, hs⟩ := hs
    exact ⟨s, hF'.trans (congrArg (· * W) hs)⟩
  apply ZnH
  intro i
  obtain ⟨a, b, c, d, FL, FR, WL, WR, k, hk, hFK, hWK⟩ := hshift i
  obtain ⟨B, hB⟩ := ZnT D hD (hg ▸ FL)
  obtain ⟨C, hC⟩ := ZnT D hD (hg ▸ FR)
  let fL := ZnU (hU i).1 hU0 (hf.symm ▸ hB)
  let fR := ZnU (hU i).2 hU0 (hf.symm ▸ hC)
  refine ⟨B, C, fL, fR, ?_⟩
  have hFL : ZnC FL = ZnC fL * ZnC WL := by
    cases hF'
    exact ZnL fL WL FL
  have hFR : ZnC FR = ZnC fR * ZnC WR := by
    cases hF'
    exact ZnL fR WR FR
  have hWR : ZnC WR ≠ 0 := by
    intro he
    have h0 : Znz 2 (ZnG i 1) 0 0 := by intro a; simp [Znx]
    have hE : ZnC h0 = 0 := by
      unfold ZnC
      rw [← HahnSeries.SummableFamily.hsum_zero]
      congr 1
      exact HahnSeries.SummableFamily.ext fun a => by change Znx _ _ 0 a = 0; simp [Znx]
    exact hW0 (ZnF WR h0 (by decide) (he.trans hE.symm))
  apply mul_right_cancel₀ hWR
  rw [← hFR, hFK, hFL, hWK]
  ring
end GradedEval
section ZeroA
open Finset
theorem ZnW {s m : ℕ} (hs : 0 < s) (hm : 0 < m) :
    (∏ a ∈ range m, ZaG s (a+1) m) = ZaG s 1 1 := by
  have hf (N : ℕ) : (∏ a ∈ range m, ZaE s (a+1) m N) =
      ZaE s 1 1 (m*N) := by
    induction N with
    | zero => simp [ZaE]
    | succ N ih =>
      unfold ZaE at *
      simp only [prod_range_succ _ N, prod_mul_distrib, ih, Nat.mul_succ m N,
        prod_range_add _ (m*N) m, one_mul]
      congr 1
      apply prod_congr rfl
      intro a _
      rw [show a+1+m*N = 1+(m*N+a) by omega]
  unfold ZaG
  rw [← map_prod]
  congr 1
  apply PowerSeries.ext
  intro l
  suffices h : ZmY l (∏ a ∈ range m, ZaF s (a+1) m) =
      ZmY l (ZaF s 1 1) from ZmZ.mp h l le_rfl
  have he (a : ℕ) : ZmY l (ZaF s (a+1) m) =
      ZmY l (ZaE s (a+1) m (l+1)) :=
    ZmZ.mpr fun _ hi => (ZaI hs hm (Nat.succ_le_succ hi)).symm
  simp only [map_prod, he]
  rw [← map_prod, hf]
  exact ZmZ.mpr fun _ hi => ZaI hs one_pos
    ((Nat.succ_le_succ hi).trans (Nat.le_mul_of_pos_left _ hm))
theorem ZnX {n : ℕ} (f : ℕ → Zas) (i : Fin n) :
    f (n-i.val) * (∏ j ∈ univ.filter (i < ·),
      f (n-i.val-(n-j.val)) * f (n-i.val+(n-j.val))) =
    (∏ a ∈ range (n-i.val-1), f (2*a+2)) * (∏ a ∈ range (n-i.val), f (2*a+1)) := by
  let h := n-i.val-1
  have H : n-i.val = h+1 := by unfold h; omega
  have u : (∏ j ∈ univ.filter (i < ·), f (n-i.val-(n-j.val))) =
      ∏ a ∈ range h, f (a+1) := by
    refine prod_bij (fun j _ => j.val-i.val-1) ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]; omega
    · simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; intros; apply Fin.ext; omega
    · intro a ha
      refine ⟨⟨i.val+1+a, by simp at ha; omega⟩, by simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; omega, by simp; omega⟩
    · simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; intros; congr 1; omega
  have v : (∏ j ∈ univ.filter (i < ·), f (n-i.val+(n-j.val))) =
      ∏ a ∈ range h, f (h+1+a+1) := by
    refine prod_bij (fun j _ => n-j.val-1) ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]; omega
    · simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; intros; apply Fin.ext; omega
    · intro a ha
      simp at ha
      refine ⟨⟨n-a-1, by omega⟩, by simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; omega, by simp; omega⟩
    · simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; intros; congr 1; omega
  have p := prod_range_add (fun a => f (a+1)) (h+1) h
  rw [show h+1+h=2*h+1 by omega, prod_range_succ, ZmP, prod_mul_distrib,
    prod_range_succ _ h] at p
  rw [prod_mul_distrib, u, v, H, prod_range_succ (fun a => f (2*a+1))]
  change f (h+1) * _ = (∏ a ∈ range h, f (2*a+2)) * _
  convert p.symm using 1 <;> ring
theorem ZnY {n : ℕ} (f : ℕ → Zas) (i : Fin n)
    (hf : ∀ a < n, f (2*a+1) = f (2*(n-1-a)+2)) :
    (∏ a ∈ range (n-i.val-1), f (2*a+2)) *
      (∏ a ∈ range (n-i.rev.val), f (2*a+1)) = ∏ a ∈ range n, f (2*a+2) := by
  let h := n-i.val-1
  have h1 : n-i.rev.val = i.val+1 := by simp only [Fin.val_rev]; omega
  have h2 : h+(i.val+1) = n := by unfold h; omega
  have p := prod_range_add (fun a => f (2*a+2)) h (i.val+1)
  rw [h2] at p
  rw [h1, p, ← prod_range_reflect (fun a => f (2*a+1))]
  congr 1
  apply prod_congr rfl
  intro a ha
  simp only [mem_range] at ha
  rw [hf _ (by omega)]
  congr 1
  omega
theorem ZnZ {s : ℕ} (hs : 0 < s) (n : ℕ) :
    ZaG s (2*n+1) (2*n+1) *
    (∏ a ∈ range n, ZaM s (2*a+2) (2*n+1)) = ZaG s 1 1 := by
  rw [← ZnW hs (show 0 < 2*n+1 by omega), prod_range_succ, ZmP,
    prod_mul_distrib, ← prod_range_reflect (fun a => ZaG s (2*a+1) (2*n+1)) n,
    mul_comm _ (ZaG s _ _)]
  congr 1
  rw [mul_comm (∏ _ ∈ _, _ : Zas), ← prod_mul_distrib]
  apply prod_congr rfl
  intro a ha
  simp only [mem_range] at ha
  rw [ZaM, show 2*n+1-(2*a+2)=2*(n-1-a)+1 by omega]
theorem level_zero_factors_A {n s : ℕ} (hs : 0 < s) :
    Zlf .typeA s (fun _ : Fin (n+1) => 0) = Zlg .typeA s n := by
  let f := fun a => ZaM s a (2*n+1)
  have hf (a : ℕ) (ha : a < n) : f (2*a+1) = f (2*(n-1-a)+2) := by
    simp only [f, ZaM, show 2*n+1-(2*a+1)=2*(n-1-a)+2 by omega,
      show 2*n+1-(2*(n-1-a)+2)=2*a+1 by omega]
    exact mul_comm _ _
  simp only [Zlf, Zlg, Zle, if_true,
    show Family.typeA ≠ .typeD by decide, if_false, Nat.sub_zero, Zlb,
    ite_self, sum_const_zero, zero_add, Zlc, Zaa, mul_zero, add_zero]
  rw [mul_assoc, ← prod_mul_distrib]
  simp_rw [ZnX (fun a => ZaM s a (2*n+1))]
  rw [prod_mul_distrib]
  rw [← Equiv.prod_comp Fin.revPerm (fun i : Fin n => ∏ a ∈ range (n-i.val), f (2*a+1)),
    ← prod_mul_distrib]
  simp only [Fin.revPerm_apply, f]
  simp_rw [fun i => ZnY (fun a => ZaM s a (2*n+1)) i hf]
  simp only [prod_const,
    card_univ, Fintype.card_fin, ← mul_pow, ZnZ hs]
end ZeroA
section RootsA
open Finset
abbrev AIndex (n : ℕ) := Σ _ : Fin n, Option (Fin n × Bool)
def rootsA (n : ℕ) : Finset (AIndex n) :=
  univ.sigma fun i => insertNone ((univ.filter (i < ·)) ×ˢ univ)
variable {n : ℕ}
def rootA (a : AIndex n) : Fin n → ℤ :=
  Pi.single a.1 1 + a.2.elim 0 (fun p => Pi.single p.1 (if p.2 then -1 else 1))
theorem Zoa {R : Type} [CommMonoid R] (f : (Fin n → ℤ) → R) :
    (∏ a ∈ rootsA n, f (rootA a)) =
    (∏ i : Fin n, f (Pi.single i 1)) * Zle (fun i j =>
      f (Pi.single i 1 + Pi.single j (-1)) * f (Pi.single i 1 + Pi.single j 1)) := by
  simp only [rootsA, prod_sigma, prod_insertNone, prod_product, Fintype.prod_bool,
    rootA, Option.elim_none, Option.elim_some, if_true, Bool.false_eq_true, if_false,
    add_zero, Zle, prod_mul_distrib]
theorem Zob (a : AIndex n) (ha : a ∈ rootsA n) (i : Fin n) (hi : i ≤ a.1) :
    rootA a i = if i = a.1 then 1 else 0 := by
  rcases a with ⟨j,_ | ⟨k,b⟩⟩
  · simp [rootA, Pi.single_apply]
  · have hj : j < k := by simpa [rootsA] using ha
    have h : i ≠ k := (lt_of_le_of_lt hi hj).ne
    simp [rootA, Pi.single_apply, h]
theorem Zoc (i : Fin n) (u v : Option (Fin n × Bool))
    (h : rootA ⟨i,u⟩ = rootA ⟨i,v⟩) : u = v := by
  simp only [rootA, add_right_inj] at h
  rcases u with _ | ⟨j,b⟩ <;> rcases v with _ | ⟨k,c⟩
  · rfl
  · have := congrFun h k
    cases c <;> simp at this
  · have := congrFun h j
    cases b <;> simp at this
  · have t := congrFun h j
    by_cases e : j = k
    · subst k
      cases b <;> cases c <;> simp_all
    · cases b <;> simp [e] at t
theorem Zod (a : AIndex n) (ha : a ∈ rootsA n) (b : AIndex n)
    (hb : b ∈ rootsA n) (hne : a ≠ b) : Znj a.1 (rootA a) (rootA b) ≠ 0 := by
  intro he
  have h : rootA b = rootA b a.1 • rootA a := sub_eq_zero.mp he
  have ht := congrFun h b.1
  rw [Zob b hb _ le_rfl, if_pos rfl, Pi.smul_apply] at ht
  rcases lt_trichotomy a.1 b.1 with e|e|e
  · rw [Zob b hb _ e.le, if_neg e.ne, zero_smul] at ht
    contradiction
  · rw [e, Zob b hb _ le_rfl, if_pos rfl, one_smul] at h
    rcases a with ⟨i,u⟩
    rcases b with ⟨j,v⟩
    change i = j at e
    subst j
    exact hne (congrArg (Sigma.mk i) (Zoc i u v h.symm))
  · rw [Zob a ha _ e.le, if_neg e.ne, smul_zero] at ht
    contradiction
def denomA (n : ℕ) := ∏ a ∈ rootsA n, (1 - Zng (rootA a))
theorem Zoe (n : ℕ) : denomA n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro a ha he
  have hv : rootA a = 0 := Zno n (sub_eq_zero.mp he).symm
  have h := Zob a ha _ le_rfl
  simp [hv] at h
end RootsA
section ProjectA
variable {n : ℕ}
def Zof (i j : Fin n) : PowerSeries (Znf n) :=
  let d := rowGap .typeA n
  PowerSeries.mk fun N => ∑ᶠ r : ℤ, if Zlh d j r = N then
    algebraMap ℚ (Znf n) (Zln .typeA r) *
      (xPower i (Zll d j r) + -xPower i (1-Zll d j r)) else 0
theorem Zog (i j : Fin n) (N : ℕ) (hd : 0 < rowGap .typeA n) :
    let d := rowGap .typeA n
    PowerSeries.coeff N (Zof i j) =
    ∑ r ∈ (Zne hd j N).toFinset,
      algebraMap ℚ (Znf n) (Zln .typeA r) *
        (xPower i (Zll d j r) - xPower i (1-Zll d j r)) := by
  dsimp only [Zof]
  rw [PowerSeries.coeff_mk]
  let S := (Zne hd j N).toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [if_pos (show Zlh _ j r = ↑N from (Zne hd j N).mem_toFinset.mp hr)]
    simp only [sub_eq_add_neg]
  · intro r hr
    simp only [Function.mem_support, ne_eq] at hr
    exact (Zne hd j N).mem_toFinset.mpr (by by_contra h; exact hr (if_neg h))
theorem Zoh (i j l : Fin n) (v : Fin n → ℤ) (c : Znf n)
    (h : ∀ e, Znk i v (xPower i e - xPower i (1-e)) =
      c * Znk i v (xPower j e - xPower j (1-e))) :
    PowerSeries.map (Znk i v) (Zof i l) =
      PowerSeries.C c * PowerSeries.map (Znk i v) (Zof j l) := by
  have hd : 0 < rowGap .typeA n := by have := i.isLt; simp [rowGap]; omega
  apply PowerSeries.ext
  intro N
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_map,
    Zog _ _ _ hd, Zog _ _ _ hd, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_mul, mul_left_comm c]
  exact congrArg (_ * ·) (h _)
theorem Zoi (j : Fin n) (a b : ℤ) : xPower j (a+b) = xPower j a * xPower j b := by
  unfold xPower
  rw [Pi.single_add, Zni]
theorem Zoj (i j : Fin n) (hij : i < j) (b : Bool) :
    let v := rootA ⟨i,some (j,b)⟩
    ∃ c : Znf n, ∀ e, Znk i v (xPower i e - xPower i (1-e)) =
      c * Znk i v (xPower j e - xPower j (1-e)) := by
  intro v
  have hj (e : ℤ) : Znk i v (xPower j e) = xPower j e := by
    simp [xPower, Zng, Znl, Znj, hij.ne]
  have hi (e : ℤ) : Znk i v (xPower i e) = xPower j (if b then e else -e) := by
    simp only [xPower, Zng, Znl]
    suffices he : Znj i v (Pi.single i e) = Pi.single j (if b then e else -e) by rw [he]
    funext u
    by_cases hu : u = i
    · subst u
      simp [Znj, v, rootA, hij.ne]
    · cases b <;> by_cases h : u = j <;>
        simp [Znj, v, rootA, hu, h, hij.ne']
  refine ⟨if b then 1 else -xPower j (-1), fun e => ?_⟩
  rw [map_sub, map_sub, hi, hi, hj, hj]
  cases b
  · simp only [Bool.false_eq_true, if_false, neg_mul, mul_sub, ← Zoi]
    rw [show -1+e=-(1-e) by omega, show -1+(1-e) = -e by omega]
    ring
  · simp
theorem Zok (a : AIndex n) (ha : a ∈ rootsA n) :
    PowerSeries.map (Znk a.1 (rootA a)).toRingHom (Zns (n := n) .typeA) = 0 := by
  let M : Matrix (Fin n) (Fin n) (PowerSeries (Znf n)) := Zof
  change PowerSeries.map _ ((∏ i : Fin n, PowerSeries.C (xPower i ((n : ℤ)-i.val-1))) * M.det) = _
  rw [map_mul, RingHom.map_det]
  apply mul_eq_zero_of_right
  rcases a with ⟨i,_ | ⟨j,b⟩⟩
  · apply Matrix.det_eq_zero_of_row_eq_zero i
    intro l
    have h (e : ℤ) : Znk i (rootA ⟨i,none⟩) (xPower i e) = 1 := by
      have ho : Znj i (rootA ⟨i,none⟩) (Pi.single i e) = 0 := by
        funext u
        by_cases he : u = i <;> simp [Znj, rootA, he]
      rw [xPower, Zng, Znl, ho]
      rfl
    exact (Zoh i i l (rootA ⟨i,none⟩) 0 (by intro e; rw [map_sub, h, h]; ring)).trans
      (by rw [map_zero, zero_mul])
  · have hij : i < j := by simpa [rootsA] using ha
    obtain ⟨c,hc⟩ := Zoj i j hij b
    let P := M.map (PowerSeries.map (Znk i (rootA ⟨i,some (j,b)⟩)).toRingHom)
    have he : P i = PowerSeries.C c • P j := funext fun l => Zoh i j l _ c hc
    change P.det = 0
    calc
      _ = (P.updateRow i (P i)).det := by rw [Matrix.updateRow_eq_self]
      _ = 0 := by rw [he, Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero hij.ne', mul_zero]
theorem Zol (n : ℕ) :
    PowerSeries.C (denomA n) ∣ Zns (n := n) .typeA := by
  apply Znr
  intro N
  refine Znq (rootsA n) Sigma.fst rootA _ ?_ Zod
  intro a ha
  simpa only [PowerSeries.coeff_map, map_zero] using!
    congrArg (PowerSeries.coeff N) (Zok a ha)
end ProjectA
section TailA
open PowerSeries (coeff C X)
open Finset
variable {n : ℕ}
def eFacA (v : Ex n) (k : ℕ) : PS n := 1 - C (Zng v) * X^k
def tailA (v : Ex n) (b : ℕ) := ZaD fun j => eFacA v (j+b)
def Zom (v : Ex n) (b l : ℕ) := ∏ j ∈ range l, eFacA v (j+b)
theorem Zon (v : Ex n) (b : ℕ) {a l : ℕ} (h : a < l) :
    coeff a (Zom v b l) = coeff a (tailA v b) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases ha : a < l
    · unfold Zom at *
      rw [prod_range_succ, eFacA, mul_sub, mul_one, ← mul_assoc, map_sub,
        PowerSeries.coeff_mul_X_pow', if_neg (by omega), sub_zero, ih ha]
    · rw [show l = a by omega, tailA, ZaD, PowerSeries.coeff_mk]
      rfl
theorem Zoo (v : Ex n) (b : ℕ) :
    tailA v b = eFacA v b * tailA v (b+1) := by
  apply PowerSeries.ext
  intro a
  rw [← Zon v b (show a < a+1+1 by omega), Zom, prod_range_succ', zero_add]
  simp only [show ∀ j, j+1+b = j+(b+1) by intro j; omega]
  rw [mul_comm, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have he := HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← Zon v (b+1) (show p.2 < a+1 by omega)]
  rfl
def Zop (v : Ex n) := Znt (Zng v) (Zng (-v))
def unitA (n : ℕ) := ∏ a ∈ rootsA n, (tailA (rootA a) 1 * tailA (-rootA a) 1)
theorem Zoq (v : Ex n) :
    Zop v = C (1 - Zng v) * (tailA v 1 * tailA (-v) 1) := by
  change tailA v 0 * tailA (-v) 1 = _
  rw [Zoo v 0, eFacA, pow_zero, mul_one, map_sub, map_one, mul_assoc]
theorem Zor (n : ℕ) :
    Znu n .typeA = ∏ a ∈ rootsA n, Zop (rootA a) := by
  rw [Zoa]
  simp only [Znu, if_true, Zop, neg_add, ← Pi.single_neg,
    neg_neg, Zni, xPower]
theorem Zos (n : ℕ) : Znu n .typeA = C (denomA n) * unitA n := by
  simp only [Zor, Zoq, prod_mul_distrib, denomA, map_prod, unitA]
theorem Zot (n : ℕ) : coeff 0 (unitA n) = 1 := by
  have h (v : Ex n) : PowerSeries.constantCoeff (tailA v 1) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, tailA, ZaD, PowerSeries.coeff_mk]
    simp [eFacA]
  simp [unitA, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod, h]
theorem Zou (n : ℕ) : Znu n .typeA ≠ 0 := by
  rw [Zos]
  apply mul_ne_zero
  · exact (map_ne_zero_iff _ PowerSeries.C_injective).mpr (Zoe n)
  · intro he
    have h := Zot n
    rw [he, map_zero] at h
    exact zero_ne_one h
theorem Zov (a : AIndex n) (ha : a ∈ rootsA n) (i : Fin n) :
    -1 ≤ rootA a i ∧ rootA a i ≤ 1 := by
  by_cases hi : i ≤ a.1
  · rw [Zob a ha i hi]
    split <;> omega
  have he : i ≠ a.1 := by omega
  rcases a with ⟨j,_ | ⟨k,b⟩⟩
  · simp [rootA, show i ≠ j from he]
  · have hj : j < k := by simpa [rootsA] using ha
    by_cases h : i = k <;> cases b <;> simp [rootA, show i ≠ j from he, h, hj.ne']
variable {m : ℤ} {w : Ex n →+ ℤ}
theorem Zow (m : ℤ) (w : Ex n →+ ℤ) : Znz m w 1 0 := by
  intro a
  by_cases ha : a = 0
  · subst a; simp [Znx, tmono]
  · simp [Znx, PowerSeries.coeff_one, ha]
theorem Zox {ι : Type} (s : Finset ι) (f : ι → PS n)
    (h : ∀ i ∈ s, Znz m w (f i) 0) : Znz m w (∏ i ∈ s, f i) 0 := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Zow m w
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact ZnK (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))
theorem Zoy (v : Ex n) (k : ℕ) (h : (k : ℤ) ≤ m*k + w v) :
    Znz m w (eFacA v k) 0 := by
  have hg : Znz m w (C (Zng v) * X^k) 0 := by
    intro a
    by_cases ha : a = k
    · subst a
      simp only [Znx, PowerSeries.coeff_C_mul_X_pow, if_true, Zng, Znv,
        tmono, HahnSeries.single_mul_single, one_mul, sub_zero]
      exact (WithTop.coe_le_coe.mpr h).trans HahnSeries.orderTop_single_le
    · simp [Znx, ha]
  rw [eFacA, sub_eq_add_neg]
  exact ZnN (Zow m w) (ZnO hg)
theorem Zoz (v : Ex n) (b l : ℕ) (hb : 0 < b) (hm : 2 ≤ m)
    (hv : 1-m ≤ w v) : Znz m w (Zom v b l) 0 := by
  apply Zox
  intro j _
  apply Zoy
  push_cast
  nlinarith [show (1:ℤ) ≤ b by omega]
theorem ZoA (v : Ex n) (b : ℕ) (hb : 0 < b) (hm : 2 ≤ m)
    (hv : 1-m ≤ w v) : Znz m w (tailA v b) 0 := by
  intro a
  have h := Zoz v b (a+1) hb hm hv a
  unfold Znx at *
  rw [Zon v b (lt_add_one a)] at h
  exact h
theorem ZoB (i : Fin n) (u : ℤ) (hu : u = -1 ∨ u = 1) :
    Znz 2 (ZnG i u) (unitA n) 0 := by
  apply Zox
  intro a ha
  have hr := Zov a ha i
  apply ZnK (B := 0) (C := 0) <;> apply ZoA _ _ one_pos (by decide) <;>
    rcases hu with rfl | rfl <;> simp [ZnG] <;> omega
end TailA
section ImagesA
open PowerSeries (coeff C X)
open Finset
variable {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {x y : LS n}
def gImg (m : ℤ) (w : Ex n →+ ℤ) (f : PS n) (x : LS n) : Prop :=
  ∃ B, ∃ h : Znz m w f B, ZnC h = x
theorem ZoC (hx : gImg m w f x) (hy : gImg m w f y) : x = y := by
  obtain ⟨_, _, rfl⟩ := hx
  obtain ⟨_, _, rfl⟩ := hy
  rfl
theorem ZoD (hx : gImg m w f x) (hy : gImg m w g y) : gImg m w (f*g) (x*y) := by
  obtain ⟨_, hf, rfl⟩ := hx
  obtain ⟨_, hg, rfl⟩ := hy
  exact ⟨_, ZnK hf hg, ZnL hf hg _⟩
theorem ZoE (hx : gImg m w f x) (hy : gImg m w g y) : gImg m w (f+g) (x+y) := by
  obtain ⟨_, hf, rfl⟩ := hx
  obtain ⟨_, hg, rfl⟩ := hy
  exact ⟨_, ZnN hf hg, ZnP hf hg _⟩
theorem gImg_C (m : ℤ) (w : Ex n →+ ℤ) (c : Znf n) : gImg m w (C c) (grade w c) := by
  rw [← PowerSeries.monomial_zero_eq_C_apply]
  obtain ⟨B,h⟩ := ZnQ m w 0 c
  exact ⟨B,h,by rw [ZnR]; simp [tmono]⟩
theorem ZoF (m : ℤ) (w : Ex n →+ ℤ) : gImg m w 1 1 := by
  simpa using gImg_C m w 1
theorem ZoG {ι : Type} (S : Finset ι) (p : ι → PS n) (z : ι → LS n)
    (h : ∀ i ∈ S, gImg m w (p i) (z i)) : gImg m w (∏ i ∈ S, p i) (∏ i ∈ S, z i) := by
  induction S using Finset.induction_on with
  | empty => simpa using ZoF m w
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact ZoD (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))
def axM (a : ℤ) (v : Ex n) : LS n := HahnSeries.single a (Zng v)
theorem ZoH (a b : ℤ) (v z : Ex n) : axM a v * axM b z = axM (a+b) (v+z) := by
  rw [axM, axM, axM, HahnSeries.single_mul_single, Zni]
theorem ZoI (n : ℕ) : axM (n := n) 0 0 = 1 := rfl
theorem ZoJ (x y : LS n) : -x*y = -(x*y) := neg_mul x y
theorem ZoK (x y : LS n) : -x * -y = x*y := neg_mul_neg x y
theorem ZoL (m : ℤ) (w : Ex n →+ ℤ) (v : Ex n) (k : ℕ) :
    gImg m w (eFacA v k) (1 - axM (m*k+w v) v) := by
  have he : C (Zng v) * X^k = PowerSeries.monomial k (Zng v) := by
    ext a
    rw [PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_monomial]
  obtain ⟨B,h⟩ := ZnQ m w k (Zng v)
  have hh : gImg m w (PowerSeries.monomial k (Zng v)) (axM (m*k+w v) v) :=
    ⟨B,h, by rw [ZnR, tmono, Zng, Znv,
      HahnSeries.single_mul_single, one_mul]; rfl⟩
  rw [eFacA, he, sub_eq_add_neg, sub_eq_add_neg (1 : LS n)]
  apply ZoE (ZoF m w)
  have hneg := ZoD (gImg_C m w (-1)) hh
  rw [map_neg, map_one, neg_one_mul, map_neg, map_one, ZoJ, one_mul] at hneg
  exact hneg
theorem ZoM (hf : Znz m w f 0) (u : ℤ) :
    (ZnC hf).coeff u =
      ∑ a ∈ range (u.toNat+1), (Znx m w f a).coeff u := by
  unfold ZnC
  apply HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset
  intro a ha
  have h := (hf a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha)
  have hh := WithTop.coe_le_coe.mp h
  exact mem_range.mpr (by omega)
theorem ZoN (m : ℤ) (w : Ex n →+ ℤ) (v : Ex n) (b : ℕ)
    (hb : 0 < b) (hm : 2 ≤ m) (hv : 1-m ≤ w v) (u : ℤ) :
    (ZnC (ZoA v b hb hm hv)).coeff u =
      (∏ j ∈ range (u.toNat+1), (1 - axM (m*((j+b : ℕ):ℤ)+w v) v)).coeff u := by
  have he := ZoC (x := ZnC (Zoz v b (u.toNat+1) hb hm hv))
    (f := Zom v b (u.toNat+1)) ⟨_,_,rfl⟩
    (ZoG _ _ _ (fun j _ => ZoL m w v (j+b)))
  rw [← he, ZoM, ZoM]
  apply sum_congr rfl
  intro a ha
  rw [Znx, Znx, Zon v b (mem_range.mp ha)]
end ImagesA
section ShiftThetaA
open PowerSeries (C)
variable {n : ℕ} {l r : Ex n →+ ℤ} {v : Ex n}
theorem ZoO {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hl : -1 ≤ l v) (hr : -1 ≤ r v) (h : 2*(a : ℤ)+l v=2*b+r v) :
    ∃ z, gImg 2 l (tailA v a) z ∧ gImg 2 r (tailA v b) z := by
  have L := ZoA v a ha (show (2:ℤ) ≤ 2 by decide) hl
  have R := ZoA v b hb (show (2:ℤ) ≤ 2 by decide) hr
  refine ⟨ZnC L, ⟨_,L,rfl⟩, _, R, ?_⟩
  apply HahnSeries.ext
  funext u
  rw [ZoN 2 r v b hb le_rfl hr, ZoN 2 l v a ha le_rfl hl]
  have hh (j : ℕ) : 2*((j+b : ℕ):ℤ)+r v = 2*((j+a : ℕ):ℤ)+l v := by omega
  simp_rw [hh]
theorem ZoP (hl : l v = -1) (hr : r v = 1) :
    ∃ z, gImg 2 l (tailA v 1) ((1-axM 1 v)*z) ∧ gImg 2 r (tailA v 1) z := by
  obtain ⟨z,L,R⟩ := ZoO (v := v) (l := l) (r := r) (a := 2) (b := 1)
    (by decide) one_pos (by omega) (by omega) (by omega)
  refine ⟨z,?_,R⟩
  rw [Zoo]
  have h := ZoL 2 l v 1
  rw [hl, show (2:ℤ)*↑(1:ℕ)+ -1 = 1 by decide] at h
  exact ZoD h L
def gShift (l r : Ex n →+ ℤ) (f : PS n) (k : LS n) : Prop :=
  ∃ z, gImg 2 l f z ∧ gImg 2 r f (k*z)
theorem ZoQ (w : Ex n →+ ℤ) (v : Ex n) :
    gImg 2 w (C (1-Zng v)) (1-axM (w v) v) := by
  have h := gImg_C 2 w (1-Zng v)
  rw [map_sub (grade w), map_one, Zng, Znv] at h
  exact h
theorem ZoR (hl : l v = -1) (hr : r v = 1) :
    gShift l r (Zop v) (-axM 1 (-v)) := by
  obtain ⟨z,L,R⟩ := ZoP hl hr
  obtain ⟨y,R',L'⟩ := ZoP (l := r) (r := l) (v := -v) (by rw [map_neg,hr])
    (by rw [map_neg,hl,neg_neg])
  have hl' := ZoQ l v
  have hr' := ZoQ r v
  rw [hl] at hl'
  rw [hr] at hr'
  rw [Zoq]
  refine ⟨_,ZoD hl' (ZoD L L'),?_⟩
  have hi : -axM 1 (-v) * (1-axM (-1) v) = 1-axM 1 (-v) := by
    rw [ZoJ, mul_sub, mul_one, ZoH, neg_add_cancel, add_neg_cancel, ZoI]
    rw [neg_sub]
  rw [← mul_assoc (-axM 1 (-v)), hi]
  convert ZoD hr' (ZoD R R') using 1
  ac_rfl
theorem ZoS (hl : l v = 1) (hr : r v = -1) :
    gShift l r (Zop v) (-axM (-1) v) := by
  obtain ⟨z,R,L⟩ := ZoR hr hl
  refine ⟨_,L,?_⟩
  rw [← mul_assoc, ZoK, ZoH, neg_add_cancel, add_neg_cancel, ZoI, one_mul]
  exact R
theorem ZoT (hl : l v = 0) (hr : r v = 0) :
    gShift l r (Zop v) 1 := by
  have h (u : Ex n) (hu : l u = 0) (hu' : r u = 0) :=
    ZoO (v := u) (l := l) (r := r) one_pos one_pos (by omega) (by omega) (by omega)
  obtain ⟨x,L,R⟩ := h v hl hr
  obtain ⟨y,L',R'⟩ := h (-v) (by simp [hl]) (by simp [hr])
  rw [Zoq]
  refine ⟨_,ZoD (ZoQ l v) (ZoD L L'),?_⟩
  rw [one_mul, hl, ← hr]
  exact ZoD (ZoQ r v) (ZoD R R')
end ShiftThetaA
section WeylA
open Finset
variable {n : ℕ} {l r : Ex n →+ ℤ} {f g : PS n} {x y : LS n}
theorem ZoU (hf : gShift l r f x) (hg : gShift l r g y) : gShift l r (f*g) (x*y) := by
  obtain ⟨a,fa,fb⟩ := hf
  obtain ⟨b,ga,gb⟩ := hg
  exact ⟨_,ZoD fa ga, by rw [mul_mul_mul_comm x]; exact ZoD fb gb⟩
theorem ZoV {ι : Type} (s : Finset ι) (p : ι → PS n) (z : ι → LS n)
    (h : ∀ i ∈ s, gShift l r (p i) (z i)) : gShift l r (∏ i ∈ s, p i) (∏ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    exact ⟨1, ZoF _ _, by rw [one_mul]; exact ZoF _ _⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact ZoU (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))
def axisA (i : Fin n) (a b : ℤ) := axM a (Pi.single i b)
theorem ZoW (i : Fin n) (a b c d : ℤ) :
    axisA i a b * axisA i c d = axisA i (a+c) (b+d) := by
  rw [axisA, axisA, axisA, ZoH, Pi.single_add]
theorem ZoX (i : Fin n) (a b : ℤ) (j : ℕ) :
    axisA i a b ^ j = axisA i (j*a) (j*b) := by
  induction j with
  | zero => simp [axisA, ZoI]
  | succ j ih => rw [pow_succ, ih, ZoW]; simp [add_mul]
theorem ZoY {R : Type} [CommMonoid R] (i : Fin n) (x y : R) :
    Zle (fun j k => (if j = i then x else 1) * (if k = i then y else 1)) =
      x^(n-1-i.val) * y^i.val := by
  have he (j : Fin n) : univ.filter (j < ·) = Ioi j := by ext; simp
  have hh : univ.filter (· < i) = Iio i := by ext; simp
  simp only [Zle, he, prod_mul_distrib, prod_const, Fin.card_Ioi,
    prod_ite_eq', mem_Ioi, ite_pow, one_pow]
  rw [if_pos (mem_univ _), ← prod_filter, hh, prod_const, Fin.card_Iio]
theorem ZoZ (i j k : Fin n) (h : j < k) :
    gShift (ZnG i (-1)) (ZnG i 1)
      (Zop (Pi.single j 1 + Pi.single k (-1)) *
       Zop (Pi.single j 1 + Pi.single k 1))
      ((if j=i then axisA i 2 (-2) else 1)*(if k=i then axisA i 0 (-2) else 1)) := by
  by_cases hj : j = i
  · subst j
    rw [if_pos rfl, if_neg h.ne', mul_one]
    have he : axisA i 2 (-2) =
        -axM 1 (-(Pi.single i 1 + Pi.single k (-1))) * -axM 1 (-(Pi.single i 1 + Pi.single k 1)) := by
      rw [ZoK, ZoH]
      unfold axisA
      congr 1
      funext u
      by_cases hu : u = i <;> by_cases hv : u = k <;> simp [hu, hv, h.ne, h.ne']
    rw [he]
    apply ZoU <;> apply ZoR <;> simp [ZnG, h.ne]
  by_cases hk : k = i
  · subst k
    rw [if_pos rfl, if_neg hj, one_mul]
    have he : axisA i 0 (-2) =
        -axM (-1) (Pi.single j 1 + Pi.single i (-1)) * -axM 1 (-(Pi.single j 1 + Pi.single i 1)) := by
      rw [ZoK, ZoH]
      unfold axisA
      congr 1
      funext u
      by_cases hu : u = i <;> by_cases hv : u = j <;> simp [hu, hv, h.ne, h.ne']
    rw [he]
    apply ZoU
    · apply ZoS <;> simp [ZnG, h.ne']
    · apply ZoR <;> simp [ZnG, h.ne']
  rw [if_neg hj, if_neg hk]
  apply ZoU <;> apply ZoT <;> simp [ZnG, Ne.symm hj, Ne.symm hk]
def Zpa (i : Fin n) := -axisA i ((rowGap .typeA n : ℤ)-2*i.val) (-(rowGap .typeA n : ℤ))
theorem Zpb (i : Fin n) :
    gShift (ZnG i (-1)) (ZnG i 1) (Znu n .typeA) (Zpa i) := by
  let a := -axisA i 1 (-1)
  have eq : Zpa i = (∏ j, if j=i then a else 1) *
      Zle (fun j k => (if j=i then axisA i 2 (-2) else 1)*(if k=i then axisA i 0 (-2) else 1)) := by
    rw [ZoY, prod_ite_eq', if_pos (mem_univ i), ZoX, ZoX, ZoW]
    unfold a Zpa
    rw [ZoJ, ZoW]
    congr 2 <;> simp only [rowGap, if_true] <;> omega
  rw [Zor, Zoa, eq]
  apply ZoU
  · apply ZoV
    intro j _
    by_cases e : j = i
    · subst j
      rw [if_pos rfl]
      unfold a axisA
      rw [Pi.single_neg]
      apply ZoR <;> simp [ZnG]
    · rw [if_neg e]
      apply ZoT <;> simp [ZnG, Ne.symm e]
  · unfold Zle
    apply ZoV
    intro j _
    apply ZoV
    intro k hk
    exact ZoZ i j k (mem_filter.mp hk).2
end WeylA
section SideA
open Finset
variable {n : ℕ}
def degA (j : Fin n) (r : ℤ) := Zlh (rowGap .typeA n) j r
def expA (j : Fin n) (b : Bool) (r : ℤ) :=
  let e := Zll (rowGap .typeA n) j r
  if b then e else 1-e
theorem Zpc (j : Fin n) : 0 < rowGap .typeA n := by
  have := j.isLt
  simp [rowGap]
  omega
theorem Zpd (j : Fin n) (r : ℤ) : 0 ≤ degA j r :=
  Zlj j (by simp [rowGap]; omega) r
def fiberA (j : Fin n) (a : ℕ) := (Zne (Zpc j) j a).toFinset
theorem Zpe (j : Fin n) (r : ℤ) (a : ℕ) : r ∈ fiberA j a ↔ degA j r = a :=
  (Zne (Zpc j) j a).mem_toFinset
def sideA (i j : Fin n) (b : Bool) : PS n :=
  PowerSeries.mk fun a => ∑ r ∈ fiberA j a, AddMonoidAlgebra.single
    (Pi.single i (expA j b r)) (Zln .typeA r)
theorem Zpf (i j : Fin n) :
    Zof i j = sideA i j true - sideA i j false := by
  apply PowerSeries.ext
  intro a
  rw [Zog i j a (Zpc j), map_sub, sideA, sideA, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  change AddMonoidAlgebra.single 0 (Zln .typeA r) * _ = _
  simp only [expA, if_true, Bool.false_eq_true, if_false, mul_sub, xPower, Zng,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
def termA (m : ℤ) (w : Ex n →+ ℤ) (i j : Fin n) (b : Bool) (r : ℤ) : LS n :=
  let v := Pi.single i (expA j b r)
  HahnSeries.single (m*degA j r + w v) (AddMonoidAlgebra.single v (Zln .typeA r))
theorem Zpg (m : ℤ) (w : Ex n →+ ℤ) (i j : Fin n) (b : Bool) (a : ℕ) :
    Znx m w (sideA i j b) a = ∑ r ∈ fiberA j a, termA m w i j b r := by
  rw [Znx, sideA, PowerSeries.coeff_mk, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [Znv, tmono, HahnSeries.single_mul_single, one_mul, termA,
    (Zpe j r a).mp hr]
theorem Zph (w : Ex n →+ ℤ) (i : Fin n) (e : ℤ) :
    w (Pi.single i e) = e * w (Pi.single i 1) := by
  have h : Pi.single i e = e • (Pi.single i 1 : Ex n) := by
    funext u
    by_cases he : u = i <;> simp [he]
  rw [h, map_zsmul, zsmul_eq_mul, Int.cast_id]
theorem Zpi {m : ℤ} (hm : 2 ≤ m) (w : Ex n →+ ℤ) (i j : Fin n) (b : Bool) :
    ∃ B : ℤ, ∀ r, degA j r - B ≤ m*degA j r + w (Pi.single i (expA j b r)) := by
  let d : ℤ := rowGap .typeA n
  let c := w (Pi.single i 1)
  let p : ℤ := (j.val:ℤ)+1-n
  let T := d * |c|
  refine ⟨(T+j.val+1)^2+1+(|p|+1)*|c|, fun r => ?_⟩
  have hg := Zlk (Zpc j) j r T
  change (2*T+1)*|r| ≤ 2*degA j r + (T+j.val+1)^2 + 1 at hg
  have hp : |expA j b r| ≤ d*|r|+(|p|+1) := by
    have e : Zll (rowGap .typeA n) j r = d*r+p := by unfold Zll d p; ring
    have h := abs_add_le (d*r) p
    rw [abs_mul, abs_of_nonneg (show 0 ≤ d by unfold d; omega)] at h
    rw [expA, e]
    split
    · omega
    · have h' := abs_sub (1:ℤ) (d*r+p)
      rw [abs_one] at h'
      omega
  have ht := mul_le_mul_of_nonneg_right hp (abs_nonneg c)
  rw [← abs_mul, add_mul, mul_right_comm d] at ht
  rw [Zph]
  change degA j r - _ ≤ m*degA j r + expA j b r * c
  unfold T at *
  linarith [sq_nonneg (d*|c|+j.val+1), abs_nonneg r, neg_abs_le (expA j b r * c), mul_le_mul_of_nonneg_right hm (Zpd j r)]
theorem Zpj {m : ℤ} (hm : 2 ≤ m) (w : Ex n →+ ℤ) (i j : Fin n) (b : Bool) :
    ∃ z, gImg m w (sideA i j b) z ∧
      ∀ u, z.coeff u = ∑ᶠ r : ℤ, (termA m w i j b r).coeff u := by
  obtain ⟨B,hB⟩ := Zpi hm w i j b
  have ht (r : ℤ) : ((degA j r - B : ℤ) : WithTop ℤ) ≤ (termA m w i j b r).orderTop :=
    (WithTop.coe_le_coe.mpr (hB r)).trans HahnSeries.orderTop_single_le
  have hb : Znz m w (sideA i j b) B := by
    intro a
    rw [Zpg, HahnSeries.le_orderTop_iff_forall]
    intro u hu
    rw [HahnSeries.coeff_sum]
    apply sum_eq_zero
    intro r hr
    have h := ht r
    rw [(Zpe _ _ _).mp hr] at h
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hu.trans_le h)
  refine ⟨ZnC hb,⟨B,hb,rfl⟩, fun u => ?_⟩
  let S := range ((u+B).toNat+1)
  let V := S.biUnion (fiberA j)
  have hmV (r : ℤ) : r ∈ V ↔ (degA j r).toNat ∈ S := by
    simp only [V, mem_biUnion, Zpe]
    constructor
    · rintro ⟨a,ha,e⟩
      simpa [e] using ha
    · exact fun h => ⟨_,h,(Int.toNat_of_nonneg (Zpd j r)).symm⟩
  have hS : {a : ℕ | (ZnB hb a).coeff u ≠ 0} ⊆ ↑S := by
    intro a ha
    have he := WithTop.coe_le_coe.mp ((hb a).trans (HahnSeries.orderTop_le_of_coeff_ne_zero ha))
    exact mem_range.mpr (by omega)
  have hV : Function.support (fun r => (termA m w i j b r).coeff u) ⊆ ↑V := by
    intro r hr
    have he := WithTop.coe_le_coe.mp ((ht r).trans (HahnSeries.orderTop_le_of_coeff_ne_zero hr))
    exact (hmV r).mpr (mem_range.mpr (by omega))
  unfold ZnC
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hS,
    finsum_eq_sum_of_support_subset _ hV, ← sum_fiberwise_of_maps_to
      (t := S) (g := fun r => (degA j r).toNat) (fun r hr => (hmV r).mp hr)]
  apply sum_congr rfl
  intro a ha
  have he : V.filter (fun r => (degA j r).toNat = a) = fiberA j a := by
    ext r
    rw [mem_filter, hmV, Zpe]
    have := Zpd j r
    constructor
    · intro h; omega
    · intro h; simp [h, ha]
  change (Znx m w (sideA i j b) a).coeff u = _
  rw [Zpg, HahnSeries.coeff_sum, he]
end SideA
section RowShiftA
variable {n : ℕ}
theorem Zpk (j : Fin n) (r : ℤ) :
    degA j (r+1) = degA j r + (rowGap .typeA n : ℤ)*r+j.val := by
  have h : (r+1)*(r+1-1)/2 = r*(r-1)/2+r := by
    rw [show (r+1)*(r+1-1) = r*(r-1)+r*2 by ring, Int.add_mul_ediv_right _ _ (by decide : (2:ℤ) ≠ 0)]
  unfold degA Zlh
  rw [h]
  ring
def jumpA (b : Bool) : ℤ := if b then 1 else -1
theorem Zpl (j : Fin n) (b : Bool) (r : ℤ) :
    -(rowGap .typeA n : ℤ) + expA j b (r+jumpA b) = expA j b r ∧
    1+(2*degA j (r+jumpA b) - expA j b (r+jumpA b)) = 2*degA j r + expA j b r := by
  have d : (rowGap .typeA n : ℤ) = 2*n-1 := by have := j.isLt; simp [rowGap]; omega
  have h := Zpk j (r+ -1)
  rw [show r+ -1+1=r by omega] at h
  cases b <;> simp only [jumpA, Bool.false_eq_true, if_false, if_true, expA, Zll] <;>
    constructor <;> linarith [Zpk j r]
theorem Zpm (b : Bool) (r : ℤ) :
    Zln .typeA r = -Zln .typeA (r+jumpA b) := by
  cases b <;> simp only [jumpA, Zln, if_true, Bool.false_eq_true, if_false, true_and] <;>
    split_ifs <;> first | omega | norm_num
def Zpn (i : Fin n) := -axisA i 1 (-(rowGap .typeA n : ℤ))
theorem Zpo (i : Fin n) :
    Zpn i = HahnSeries.single 1 (-xPower i (-(rowGap .typeA n : ℤ))) := by
  rw [HahnSeries.single_neg]
  rfl
theorem Zpp (i j : Fin n) (b : Bool) (r : ℤ) :
    termA 2 (ZnG i 1) i j b r =
      Zpn i * termA 2 (ZnG i (-1)) i j b (r+jumpA b) := by
  obtain ⟨he,hg⟩ := Zpl j b r
  rw [Zpo, termA, termA, HahnSeries.single_mul_single]
  have hu (a e : ℤ) : ZnG i a (Pi.single i e) = a * e := by simp [ZnG]
  simp only [hu, one_mul, neg_one_mul, ← sub_eq_add_neg]
  rw [hg, xPower, Zng, neg_mul, AddMonoidAlgebra.single_mul_single,
    ← Pi.single_add, he, one_mul, Zpm b r, AddMonoidAlgebra.single_neg]
theorem Zpq (i p j : Fin n) (b : Bool) :
    gShift (ZnG i (-1)) (ZnG i 1) (sideA p j b)
      (if p=i then Zpn i else 1) := by
  obtain ⟨x,L,hx⟩ := Zpj (m := 2) le_rfl (ZnG i (-1)) p j b
  obtain ⟨y,R,hy⟩ := Zpj (m := 2) le_rfl (ZnG i 1) p j b
  refine ⟨x,L,?_⟩
  convert R using 1
  apply HahnSeries.ext
  funext u
  by_cases e : p=i
  · subst p
    rw [if_pos rfl, Zpo, HahnSeries.coeff_single_mul, hx, hy, mul_finsum]
    rw [← finsum_comp_equiv (Equiv.addRight (jumpA b)) (f := fun r =>
      -xPower i (-(rowGap .typeA n : ℤ)) * (termA 2 (ZnG i (-1)) i j b r).coeff (u-1))]
    apply congrArg finsum
    funext r
    rw [Zpp, Zpo, HahnSeries.coeff_single_mul]
    rfl
  · rw [if_neg e, one_mul, hx, hy]
    simp [termA, ZnG, Ne.symm e]
theorem Zpr {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {x : LS n}
    (h : gImg m w f x) : gImg m w (-f) (-x) := by
  have he := ZoD (gImg_C m w (-1)) h
  rw [map_neg, map_one, neg_one_mul, map_neg, map_one, ZoJ, one_mul] at he
  exact he
theorem Zps (i p j : Fin n) :
    gShift (ZnG i (-1)) (ZnG i 1) (Zof p j)
      (if p=i then Zpn i else 1) := by
  obtain ⟨x,L,R⟩ := Zpq i p j true
  obtain ⟨y,L',R'⟩ := Zpq i p j false
  rw [Zpf, sub_eq_add_neg]
  refine ⟨_,ZoE L (Zpr L'),?_⟩
  rw [mul_add]
  have h (x y : LS n) : x * -y = -(x*y) := mul_neg x y
  rw [h]
  exact ZoE R (Zpr R')
end RowShiftA
section FactorizationA
open Finset
variable {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ}
theorem Zpt {ι : Type} (s : Finset ι) (p : ι → PS n) (z : ι → LS n)
    (h : ∀ i ∈ s, gImg m w (p i) (z i)) : gImg m w (∑ i ∈ s, p i) (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simpa using gImg_C m w 0
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact ZoE (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))
theorem Zpu (M : Matrix (Fin n) (Fin n) (PS n)) (N : Matrix (Fin n) (Fin n) (LS n))
    (h : ∀ i j, gImg m w (M i j) (N i j)) : gImg m w M.det N.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply Zpt
  intro σ _
  apply ZoD
  · simpa only [map_intCast] using gImg_C m w (↑(Equiv.Perm.sign σ : ℤ))
  · exact ZoG _ _ _ (fun i _ => h _ _)
theorem Zpv (i : Fin n) :
    gShift (ZnG i (-1)) (ZnG i 1)
      (Matrix.of fun p j : Fin n => Zof p j).det (Zpn i) := by
  unfold gShift
  have h := Zps i
  unfold gShift at h
  choose A hA hB using h
  refine ⟨(Matrix.of A).det, Zpu _ _ hA, ?_⟩
  have e := Zpu (m := 2) (w := ZnG i 1) (Matrix.of fun p j => Zof p j)
    (Matrix.of fun p j => (if p=i then Zpn i else 1) * Matrix.of A p j) hB
  rw [Matrix.det_mul_column (fun p => if p=i then Zpn i else 1), prod_ite_eq',
    if_pos (mem_univ i)] at e
  exact e
theorem Zpw (m : ℤ) (w : Ex n →+ ℤ) (p : Fin n) (e : ℤ) :
    gImg m w (PowerSeries.C (xPower p e)) (axisA p (w (Pi.single p e)) e) := by
  have h := gImg_C m w (xPower p e)
  rw [xPower, Zng, Znv] at h
  exact h
theorem Zpx (i p : Fin n) (e : ℤ) :
    gShift (ZnG i (-1)) (ZnG i 1) (PowerSeries.C (xPower p e))
      (if p=i then axisA i (2*e) 0 else 1) := by
  refine ⟨_, Zpw 2 (ZnG i (-1)) p e, ?_⟩
  have h := Zpw 2 (ZnG i 1) p e
  by_cases he : p=i
  · subst p
    rw [if_pos rfl, ZoW, zero_add,
      show 2*e+ZnG i (-1) (Pi.single i e) = ZnG i 1 (Pi.single i e) by
        simp [ZnG]; ring]
    exact h
  · rw [if_neg he, one_mul, show ZnG i (-1) (Pi.single p e) = ZnG i 1 (Pi.single p e)
      by simp [ZnG, Ne.symm he]]
    exact h
theorem Zpy (i : Fin n) :
    gShift (ZnG i (-1)) (ZnG i 1) (Zns (n := n) .typeA)
      (Zpa i) := by
  have h := ZoV (l := ZnG i (-1)) (r := ZnG i 1) univ
    (fun p : Fin n => PowerSeries.C (xPower p ((n:ℤ)-p.val-1)))
    (fun p => if p=i then axisA i (2*((n:ℤ)-p.val-1)) 0 else 1)
    (fun p _ => Zpx i p _)
  rw [prod_ite_eq', if_pos (mem_univ i)] at h
  have h' := ZoU h (Zpv i)
  rw [Zpn, mul_comm _ (-axisA _ _ _), ZoJ, ZoW, add_zero,
    show 1+2*((n:ℤ)-i.val-1) = (rowGap .typeA n : ℤ)-2*i.val by simp [rowGap]; omega] at h'
  exact h'
theorem affine_factorization_A (n : ℕ) :
    ∃ scalar : PowerSeries ℚ, Zns (n := n) .typeA =
      PowerSeries.map (algebraMap ℚ (Znf n)) scalar * Znu n .typeA := by
  refine ZnV (Zoe n) (Zol n) (Zos n) (Zot n)
    (Zou n) (fun i => ⟨ZoB i _ (.inl rfl), ZoB i _ (.inr rfl)⟩) ?_
  intro i
  obtain ⟨x,⟨a,FL,hFL⟩,⟨b,FR,hFR⟩⟩ := Zpy i
  obtain ⟨y,⟨c,WL,hWL⟩,⟨d,WR,hWR⟩⟩ := Zpb i
  refine ⟨a,b,c,d,FL,FR,WL,WR,Zpa i,?_,by rw [hFL,hFR],by rw [hWL,hWR]⟩
  have h (a b : ℤ) : axisA i a b ≠ 0 := by
    intro he
    have hx := ZoW i a b (-a) (-b)
    rw [he, zero_mul, add_neg_cancel, add_neg_cancel, axisA, Pi.single_zero, ZoI] at hx
    exact zero_ne_one hx
  exact neg_ne_zero.mpr (h _ _)
end FactorizationA
section SpecA
open PowerSeries (coeff C X)
open Finset
variable {n : ℕ}
def Zpz (n : ℕ) : Znf n →+* ℚ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℚ) 1 (fun _ _ => Commute.all _ _)
theorem ZpA (v : Ex n) (c : ℚ) :
    Zpz n (AddMonoidAlgebra.single v c) = c := by
  simp [Zpz, AddMonoidAlgebra.liftNCRingHom_single]
def ZpB (n : ℕ) : LS n →+* Zas where
  toFun z := z.map (Zpz n)
  map_zero' := HahnSeries.map_zero (Zpz n).toMonoidWithZeroHom.toZeroHom
  map_one' := HahnSeries.map_one (Zpz n).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (Zpz n).toNonUnitalRingHom
  map_add' _ _ := HahnSeries.map_add (Zpz n).toAddMonoidHom
theorem ZpC (z : LS n) (u : ℤ) :
    (ZpB n z).coeff u = Zpz n (z.coeff u) := rfl
theorem ZpD (u : ℤ) (v : Ex n) (c : ℚ) :
    ZpB n (HahnSeries.single u (AddMonoidAlgebra.single v c)) = HahnSeries.single u c := by
  apply HahnSeries.ext
  funext a
  rw [ZpC, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split <;> simp [ZpA]
def specA (m : ℤ) (w : Ex n →+ ℤ) (f : PS n) (x : Zas) : Prop :=
  ∃ z, gImg m w f z ∧ ZpB n z = x
variable {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {x y : Zas}
theorem ZpE (hx : specA m w f x) (hy : specA m w f y) : x = y := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,h',rfl⟩ := hy
  rw [ZoC h h']
theorem ZpF (hx : specA m w f x) (hy : specA m w g y) : specA m w (f*g) (x*y) := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,h',rfl⟩ := hy
  exact ⟨_,ZoD h h',map_mul _ _ _⟩
theorem ZpG {ι : Type} (s : Finset ι) (p : ι → PS n) (z : ι → Zas)
    (h : ∀ i ∈ s, specA m w (p i) (z i)) : specA m w (∏ i ∈ s, p i) (∏ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact ⟨_,ZoF _ _,map_one _⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact ZpF (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))
theorem ZpH (P : Matrix (Fin n) (Fin n) (PS n)) (Q : Matrix (Fin n) (Fin n) Zas)
    (h : ∀ i j, specA m w (P i j) (Q i j)) : specA m w P.det Q.det := by
  unfold specA at h
  choose Z hZ hE using h
  refine ⟨_,Zpu _ (Matrix.of Z) hZ,?_⟩
  rw [RingHom.map_det]
  congr 1
  exact Matrix.ext fun i j => hE i j
theorem ZpI (p : PowerSeries ℚ) (u : ℤ) (hu : u < 0) :
    (HahnSeries.ofPowerSeries ℤ ℚ p).coeff u = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨N,h⟩
  change (N : ℤ) = u at h
  omega
theorem ZpJ (a : ℕ) :
    HahnSeries.ofPowerSeries ℤ ℚ (X^a) = HahnSeries.single (a:ℤ) 1 := by
  apply HahnSeries.ext
  funext u
  by_cases hu : u < 0
  · rw [ZpI _ _ hu, HahnSeries.coeff_single, if_neg (by omega)]
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hu)
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_X_pow, HahnSeries.coeff_single]
    simp [eq_comm]
theorem ZpK {s M a : ℕ} (hs : 0 < s) (hM : 2 ≤ M) (ha : 0 < a)
    (v : Ex n) (hw : (s:ℤ)*M + w v = (s:ℤ)*a) :
    specA ((s:ℤ)*M) w (tailA v 1) (ZaG s a M) := by
  have hm : (2:ℤ) ≤ (s:ℤ)*M := by exact_mod_cast (by nlinarith : 2 ≤ s*M)
  have hv : 1-(s:ℤ)*M ≤ w v := by
    have h : (0:ℤ) < (s:ℤ)*a := by positivity
    omega
  have h := ZoA v 1 one_pos hm hv
  refine ⟨_, ⟨0,h,rfl⟩, ?_⟩
  apply HahnSeries.ext
  funext u
  rw [ZpC, ZoN _ w v 1 one_pos hm hv]
  rw [← ZpC, map_prod]
  have he (j : ℕ) : ZpB n (1-axM ((s:ℤ)*M*((j+1:ℕ):ℤ)+w v) v) =
      HahnSeries.ofPowerSeries ℤ ℚ (1-X^(s*(a+M*j))) := by
    rw [map_sub, map_one, axM, Zng, ZpD, map_sub, map_one (HahnSeries.ofPowerSeries ℤ ℚ), ZpJ]
    rw [show (s:ℤ)*M*((j+1:ℕ):ℤ)+w v = (↑(s*(a+M*j):ℕ):ℤ) by push_cast; linarith]
  simp_rw [he]
  rw [← map_prod]
  change (HahnSeries.ofPowerSeries ℤ ℚ (ZaE s a M (u.toNat+1))).coeff u =
    (HahnSeries.ofPowerSeries ℤ ℚ (ZaF s a M)).coeff u
  by_cases hu : u < 0
  · rw [ZpI _ _ hu, ZpI _ _ hu]
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hu)
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      Int.toNat_natCast, ZaI hs (by omega) le_rfl]
theorem ZpL {s M a : ℕ} (hs : 0 < s) (ha : 0 < a) (hM : a < M)
    (v : Ex n) (hw : w v = (s:ℤ)*a) :
    specA ((s:ℤ)*M) w (Zop v) (ZaM s a M) := by
  have h1 := ZpK (a := a+M) (w := w) (M := M) hs (by omega) (by omega) v
    (by rw [hw]; push_cast; ring)
  have h2 := ZpK (a := M-a) (w := w) (M := M) hs (by omega) (by omega) (-v)
    (by rw [map_neg,hw,Nat.cast_sub hM.le]; ring)
  have h0 : specA ((s:ℤ)*M) w (C (1-Zng v)) (1-qInt s a) := by
    refine ⟨_,gImg_C _ w (1-Zng v),?_⟩
    rw [map_sub (grade w),map_one,Zng,Znv,map_sub,map_one,ZpD,hw,qInt]
  rw [Zoq, ZaM, ZaK (a := a) hs (by omega), mul_assoc]
  exact ZpF h0 (ZpF h1 h2)
end SpecA
section WeightsA
variable {n : ℕ}
def wtA (s : ℕ) (k : Fin (n+1) → ℕ) : Ex n →+ ℤ where
  toFun v := ∑ i, (s:ℤ) * Zlb k i * v i
  map_add' v u := by simp [mul_add, Finset.sum_add_distrib]
  map_zero' := by simp
theorem ZpM (s : ℕ) (k : Fin (n+1) → ℕ) (i : Fin n) (e : ℤ) :
    wtA s k (Pi.single i e) = (s:ℤ)*Zlb k i*e := by
  simp [wtA, Pi.single_apply, mul_ite]
theorem ZpN (k : Fin (n+1) → ℕ) (i : Fin n) :
    0 < Zlb k i ∧ 2*Zlb k i < Zlc .typeA k := by
  have h : (∑ j : Fin (n+1), if i.val < j.val then k j else 0) ≤ Zaa k := by
    apply Finset.sum_le_sum
    intro j _
    split <;> omega
  simp only [Zlb,Zlc,if_true]
  omega
theorem ZpO (k : Fin (n+1) → ℕ) (i j : Fin n) (h : i < j) :
    Zlb k j < Zlb k i := by
  have he : (∑ a : Fin (n+1), if j.val < a.val then k a else 0) ≤
      ∑ a : Fin (n+1), if i.val < a.val then k a else 0 := by
    apply Finset.sum_le_sum
    intro a _
    split_ifs <;> omega
  unfold Zlb
  omega
def ZpP (s : ℕ) (k : Fin (n+1) → ℕ) :=
  let m := Zlc .typeA k
  (∏ i, ZaM s (Zlb k i) m) *
    Zle (fun i j => ZaM s (Zlb k i - Zlb k j) m *
      ZaM s (Zlb k i + Zlb k j) m)
theorem ZpQ (s : ℕ) (k : Fin (n+1) → ℕ) :
    Zlf .typeA s k =
      ZaG s (Zlc .typeA k) (Zlc .typeA k) ^ n * ZpP s k := by
  simp only [Zlf, ZpP, if_true, show Family.typeA ≠ .typeD by decide,
    if_false, Nat.sub_zero, mul_assoc]
theorem ZpR {s : ℕ} (hs : 0 < s) (k : Fin (n+1) → ℕ) :
    specA ((s:ℤ)*Zlc .typeA k) (wtA s k) (Znu n .typeA) (ZpP s k) := by
  rw [Zor,Zoa,ZpP]
  apply ZpF
  · apply ZpG
    intro i _
    have h := ZpN k i
    exact ZpL hs h.1 (by omega) _ (by rw [ZpM,mul_one])
  · unfold Zle
    apply ZpG
    intro i _
    apply ZpG
    intro j hj
    have hi := ZpN k i
    have he := ZpO k i j (Finset.mem_filter.mp hj).2
    apply ZpF
    · apply ZpL hs (by omega) (by omega)
      rw [map_add,ZpM,ZpM,Nat.cast_sub he.le]
      ring
    · apply ZpL hs (by omega) (by omega)
      rw [map_add,ZpM,ZpM,Nat.cast_add]
      ring
end WeightsA
section EvalDetA
variable {n : ℕ}
theorem ZpS {m : ℤ} (hm : 2 ≤ m) (w : Ex n →+ ℤ) (i j : Fin n) (b : Bool) (u : ℤ) :
    Function.HasFiniteSupport (fun r => (termA m w i j b r).coeff u) := by
  obtain ⟨B,hB⟩ := Zpi hm w i j b
  apply ((Finset.range ((u+B).toNat+1)).biUnion (fiberA j)).finite_toSet.subset
  intro r hr
  have ht : ((degA j r - B : ℤ) : WithTop ℤ) ≤ (termA m w i j b r).orderTop :=
    (WithTop.coe_le_coe.mpr (hB r)).trans HahnSeries.orderTop_single_le
  have he := WithTop.coe_le_coe.mp (ht.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hr))
  exact Finset.mem_biUnion.mpr ⟨(degA j r).toNat,Finset.mem_range.mpr (by omega),
    (Zpe _ _ _).mpr (Int.toNat_of_nonneg (Zpd j r)).symm⟩
theorem ZpT (s h : ℕ) (e : ℤ) :
    qRat s ((h:ℚ)*e) = HahnSeries.single ((s:ℤ)*h*e) 1 := by
  have he : (s:ℚ)*((h:ℚ)*e) = (((s:ℤ)*h*e:ℤ):ℚ) := by push_cast; ring
  rw [qRat,he,Int.floor_intCast]
theorem ZpU (s : ℕ) (k : Fin (n+1) → ℕ) (i j : Fin n) (b : Bool) (r : ℤ) :
    ZpB n (termA ((s:ℤ)*Zlc .typeA k) (wtA s k) i j b r) =
      HahnSeries.C (Zln .typeA r) * qInt s ((Zlc .typeA k:ℤ)*degA j r) *
        qRat s ((Zlb k i:ℚ)*(expA j b r:ℚ)) := by
  rw [termA,ZpD,ZpM,ZpT,qInt,HahnSeries.C_apply,
    HahnSeries.single_mul_single,HahnSeries.single_mul_single,mul_one,mul_one,zero_add,mul_assoc (s:ℤ) (Zlc .typeA k:ℤ)]
theorem ZpV {s : ℕ} (hs : 0 < s) (hn : ZkC .typeA n)
    (k : Fin (n+1) → ℕ) (i j : Fin n) :
    specA ((s:ℤ)*Zlc .typeA k) (wtA s k) (Zof i j)
      (Zca (Zlo .typeA s k i j) (Zlp .typeA hn hs k i j).1
        (Zlp .typeA hn hs k i j).2) := by
  let m := (s:ℤ)*Zlc .typeA k
  have hm : 2 ≤ m := by
    have h : 2 ≤ Zlc .typeA k := by have := i.isLt; simp [Zlc]; omega
    unfold m
    exact_mod_cast (show 2 ≤ s*Zlc .typeA k by nlinarith)
  obtain ⟨x,hx,ex⟩ := Zpj hm (wtA s k) i j true
  obtain ⟨y,hy,ey⟩ := Zpj hm (wtA s k) i j false
  rw [Zpf, sub_eq_add_neg]
  refine ⟨_, ZoE hx (Zpr hy), ?_⟩
  apply HahnSeries.ext
  funext u
  have hf := ZpS hm (wtA s k) i j true u
  have hg := ZpS hm (wtA s k) i j false u
  have hsub : Function.HasFiniteSupport (fun r => (termA m (wtA s k) i j true r).coeff u - (termA m (wtA s k) i j false r).coeff u) := hf.sub hg
  rw [ZpC, ← sub_eq_add_neg, HahnSeries.coeff_sub,ex,ey,← finsum_sub_distrib hf hg,
    map_finsum (Zpz n) hsub,Zca,HahnSeries.SummableFamily.coeff_hsum]
  apply congrArg finsum
  funext r
  change Zpz n ((termA m (wtA s k) i j true r).coeff u - (termA m (wtA s k) i j false r).coeff u) = (Zlo .typeA s k i j r).coeff u
  unfold m
  rw [map_sub, ← ZpC, ← ZpC, ZpU, ZpU,
    ← HahnSeries.coeff_sub, ← mul_sub]
  simp only [Zlo,Zld,show Family.typeA ≠ .typeD by decide,if_false,if_true,
    neg_zero,add_zero,expA,Bool.false_eq_true,degA,sub_eq_add_neg]
theorem ZpW {s : ℕ} (hs : 0 < s) (hn : ZkC .typeA n) (k : Fin (n+1) → ℕ) :
    specA ((s:ℤ)*Zlc .typeA k) (wtA s k) (Zns (n := n) .typeA)
      (Zlq .typeA hn hs k) := by
  let D : Matrix (Fin n) (Fin n) (PS n) := Zof
  change specA _ _ ((∏ i : Fin n, PowerSeries.C (xPower i ((n:ℤ)-i.val-1))) * D.det) _
  rw [Zlq]
  apply ZpF
  · apply ZpG
    intro i _
    refine ⟨_,Zpw _ _ i _,?_⟩
    rw [axisA,axM,Zng,ZpD,ZpM,Zld,
      if_neg (show Family.typeA ≠ .typeD by decide),sub_zero,
      show ((n-i.val-1:ℕ):ℚ) = (((n:ℤ)-i.val-1:ℤ):ℚ) by
        rw [show (n:ℤ)-i.val-1 = (↑(n-i.val-1:ℕ):ℤ) by omega]; simp,
      ZpT]
  · exact ZpH _ _ (ZpV hs hn k)
end EvalDetA
section ScalarA
open PowerSeries (coeff expand)
open Finset
variable {n M : ℕ}
def dilA (M : ℕ) (hp : 0 < M) : PowerSeries ℚ →+* Zas :=
  (HahnSeries.ofPowerSeries ℤ ℚ).comp (expand M hp.ne').toRingHom
theorem ZpX (hp : 0 < M) : Function.Injective (dilA M hp) := by
  intro f g he
  have h := HahnSeries.ofPowerSeries_injective (Γ := ℤ) he
  apply PowerSeries.ext
  intro a
  change expand M hp.ne' f = expand M hp.ne' g at h
  simpa only [PowerSeries.coeff_expand_mul] using congrArg (coeff (M*a)) h
theorem ZpY (w : Ex n →+ ℤ) (p : PowerSeries ℚ) (a : ℕ) :
    Znx M w (PowerSeries.map (algebraMap ℚ (Znf n)) p) a =
      HahnSeries.single (↑M * ↑a : ℤ) (AddMonoidAlgebra.single 0 (coeff a p)) := by
  rw [Znx, PowerSeries.coeff_map]
  change tmono _ * grade w (AddMonoidAlgebra.single 0 (coeff a p)) = _
  rw [Znv, map_zero, tmono, HahnSeries.single_mul_single, add_zero, one_mul]
theorem ZpZ (hp : 0 < M) (w : Ex n →+ ℤ) (p : PowerSeries ℚ) :
    specA M w (PowerSeries.map (algebraMap ℚ (Znf n)) p) (dilA M hp p) := by
  let f := PowerSeries.map (algebraMap ℚ (Znf n)) p
  have hb : Znz M w f 0 := by
    intro a
    unfold f
    rw [ZpY, sub_zero]
    exact (WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.le_mul_of_pos_left a hp :
      (a:ℤ) ≤ (M:ℤ)*a)).trans HahnSeries.orderTop_single_le
  refine ⟨_,⟨_,hb,rfl⟩,?_⟩
  apply HahnSeries.ext
  funext u
  rw [ZpC,ZoM,map_sum]
  simp only [ZpY,← ZpC,ZpD]
  change _ = (HahnSeries.ofPowerSeries ℤ ℚ (expand M hp.ne' p)).coeff u
  by_cases hu : u < 0
  · rw [ZpI _ _ hu]
    apply sum_eq_zero
    intro a _
    have h : (0:ℤ) ≤ M*(a:ℤ) := by positivity
    rw [HahnSeries.coeff_single,if_neg (by omega)]
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hu)
  rw [HahnSeries.ofPowerSeries_apply_coeff,Int.toNat_natCast]
  by_cases hk : M ∣ k
  · obtain ⟨b,rfl⟩ := hk
    rw [PowerSeries.coeff_expand_mul, sum_eq_single b]
    · rw [Nat.cast_mul,HahnSeries.coeff_single_same]
    · intro a _ ha
      rw [HahnSeries.coeff_single, if_neg]
      intro h
      apply ha
      exact Nat.eq_of_mul_eq_mul_left hp (by exact_mod_cast h.symm)
    · exact fun h => (h (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left b hp)))).elim
  rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hk]
  apply sum_eq_zero
  intro a _
  rw [HahnSeries.coeff_single, if_neg]
  exact fun he => hk ⟨a,by exact_mod_cast he⟩
theorem Zqa {s : ℕ} (hs : 0 < s) (hm : 0 < M) :
    dilA (s*M) (Nat.mul_pos hs hm) (ZaF 1 1 1) = ZaG s M M := by
  let h := Nat.mul_pos hs hm
  suffices he : expand (s*M) h.ne' (ZaF 1 1 1) = ZaF s M M from
    congrArg (HahnSeries.ofPowerSeries ℤ ℚ) he
  apply PowerSeries.ext
  intro a
  have he : expand (s*M) h.ne' (ZaE 1 1 1 (a+1)) =
      ZaE s M M (a+1) := by
    simp only [ZaE, map_prod, map_sub, map_one, map_pow, PowerSeries.expand_X,
      ← pow_mul, one_mul]
    apply prod_congr rfl
    intro j _
    rw [show s*M*(1+j) = s*(M+M*j) by ring]
  rw [← ZaI hs hm le_rfl, ← he, PowerSeries.coeff_expand,
    PowerSeries.coeff_expand,ZaI one_pos one_pos
      (Nat.succ_le_succ (Nat.div_le_self a (s*M)))]
theorem spec_formula_A {s : ℕ} (hs : 0 < s) (hn : ZkC .typeA n)
    (k : Fin (n+1) → ℕ) {p : PowerSeries ℚ}
    (hp : Zns (n := n) .typeA =
      PowerSeries.map (algebraMap ℚ (Znf n)) p * Znu n .typeA) :
    Zlq .typeA hn hs k =
      dilA (s*Zlc .typeA k) (Nat.mul_pos hs (by simp [Zlc])) p * ZpP s k := by
  have h := ZpW hs hn k
  rw [hp, ← Nat.cast_mul] at h
  refine ZpE h (ZpF (ZpZ _ _ _) ?_)
  rw [Nat.cast_mul]
  exact ZpR hs k
end ScalarA
section EmptyA
theorem Zqb (d N : ℕ) :
    Nat.card (ArrOf 0 d N (fun _ => 0)) = if N = 0 then 1 else 0 := by
  by_cases h : N = 0
  · subst N
    let : Unique (ArrOf 0 d 0 (fun _ => 0)) :=
      ⟨⟨⟨fun _ j => Fin.elim0 j, by
        refine ⟨by simp [weight],fun _ j => Fin.elim0 j,?_⟩
        intro p _
        simp [Zao]⟩⟩,
        fun _ => Subtype.ext (funext fun _ => funext fun j => Fin.elim0 j)⟩
    simp
  · have he : IsEmpty (ArrOf 0 d N (fun _ => 0)) := by
      constructor
      intro f
      have hz (r : Fin (d+1)) (j : Fin N) : (f.val r j).val = 0 := by
        by_cases hp : ZhL (r,j)
        · exact Nat.eq_zero_of_le_zero (Zie f (r,j) hp)
        · exact f.prop.2.1 r j hp
      apply h
      rw [← f.prop.1]
      simp [weight,hz]
    simp [h]
theorem empty_series_A {s : ℕ} (hs : 0 < s) (n : ℕ) :
    ZaN s (Zaq .typeA (fun _ : Fin (n+1) => 0)) = 1 := by
  have he : Zac .typeA (fun _ : Fin (n+1) => 0) = fun _ => 0 := by
    funext i
    simp [Zac]
  unfold ZaN Zaq
  rw [he, show Zaa (fun _ : Fin (n+1) => 0) = 0 by simp [Zaa]]
  conv_rhs => rw [← (HahnSeries.ofPowerSeries ℤ ℚ).map_one]
  congr 1
  apply PowerSeries.ext
  intro a
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases ha : s ∣ a
  · obtain ⟨b,rfl⟩ := ha
    rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hs,Zqb]
    simp [hs.ne']
  · have h : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
    rw [if_neg ha,if_neg h]
end EmptyA
section CalibrateA
theorem calibrated_A {n s : ℕ} (hs : 0 < s) (hn : ZkC .typeA n)
    (h0 : Zlq .typeA hn hs (fun _ : Fin (n+1) => 0) =
      Zlr .typeA * Zlg .typeA s n)
    (k : Fin (n+1) → ℕ) :
    Zlq .typeA hn hs k = Zlr .typeA * Zlf .typeA s k := by
  let z := fun _ : Fin (n+1) => 0
  obtain ⟨p,hp⟩ := affine_factorization_A n
  have hz : Zlg .typeA s n ≠ 0 := by
    rw [Zlg,if_pos rfl]
    exact pow_ne_zero _ (ZaL hs one_pos)
  have he : Zlg .typeA s n =
      ZaG s (Zlc .typeA z) (Zlc .typeA z)^n * ZpP s z :=
    (level_zero_factors_A hs).symm.trans (ZpQ s z)
  have ht : ZpP s z ≠ 0 := by
    intro h
    exact hz (he.trans (by rw [h,mul_zero]))
  have hscl : p = 2 * ZaF 1 1 1 ^ n := by
    apply ZpX (Nat.mul_pos hs (show 0 < Zlc .typeA z by simp [Zlc]))
    apply mul_right_cancel₀ ht
    rw [← spec_formula_A hs hn z hp,map_mul,map_ofNat,map_pow,Zqa hs (show 0 < Zlc .typeA z by simp [Zlc]),
      mul_assoc,← he]
    exact h0
  rw [spec_formula_A hs hn k hp, hscl, map_mul, map_ofNat, map_pow, Zqa hs (show 0 < Zlc .typeA k by simp [Zlc]),
    mul_assoc, ← ZpQ]
  rfl
end CalibrateA
theorem affine_evaluation_A {n : ℕ} (hn : ZkC .typeA n) (k : Fin (n+1) → ℕ)
    (hd : 0 < rowGap .typeA n) :
    let s := scale (rowGap .typeA n)
    Zlq (s := s) .typeA hn (by unfold s scale; omega) k =
      Zlr .typeA * Zlf .typeA s k := by
  intro s
  have hs : 0 < s := by unfold s scale; omega
  have h := bilateral_reduction_A (n := n) (by simpa [ZkC] using hn) (fun _ => 0) hd
  dsimp only at h
  rw [empty_series_A hs,one_mul] at h
  exact calibrated_A hs hn h.symm k
theorem typeA_proved :
    ∀ (n : ℕ) (k : Fin (n + 1) → ℕ) (d : ℕ),
      (Nat.card {f : OMA.S_arxiv_2404_03851.Frequencies n d //
        OMA.S_arxiv_2404_03851.IsAdmissible k f} : ℚ) =
        PowerSeries.coeff d (OMA.S_arxiv_2404_03851.productSide d k) :=
  Znd affine_evaluation_A
end
end OMA.CMPP
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_03851.main := OMA.CMPP.typeA_proved
