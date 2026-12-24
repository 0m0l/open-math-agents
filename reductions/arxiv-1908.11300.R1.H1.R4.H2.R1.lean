import OMAReductions.R_arxiv_1908_11300_R1_H1_R4

-- Reduction arxiv-1908.11300.R1.H1.R4.H2.R1 of step arxiv-1908.11300.R1.H1.R4.H2
-- Credit: @lettucrisp
-- The pentagon core and the layers are copied from the accepted reduction
-- arxiv-1908.11300.R1.H1.R3.H1.R1 (same author); the small cores are new.

/-!
# Two triangles, many pentagons and longer odd circuits

The core is an affine labelling of `r` pentagons (`r ≥ 5`) with its two end cycles
replaced so that the differences `±1` stay unused (for `r ≡ 0 (mod 3)`: the core for
`r - 1` plus one pentagon layer closing with `-2`). Further odd circuits are wrapped
around it as layers whose crossing differences lie above everything inside, each closing
with its own unused signed value. Triangles are such layers closing with `±1`.

The transport lemmas (`hasGDL_of_nat`, `hasGDL_perm`, `finRotate_val`) are adapted from
the accepted reductions arxiv-1908.11300.R1 and R1.H1.R4 (Apache-2.0 Left to Solve
repository), and the block layer from the `extend_of_block` lemma of R1.H1.R4.
-/

namespace C5TriGDL

open OMA.S_arxiv_1908_11300

/-!
The transport lemmas below are adapted from the accepted reduction
arxiv-1908.11300.R1 in the Apache-2.0 Left to Solve repository.
-/

lemma card_vert (ks : List ℕ) : Fintype.card (Vert ks) = ks.sum := by
  simp only [Vert, Fintype.card_sigma, Fintype.card_fin]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ]

lemma hasGDL_of_nat {ks : List ℕ} (f : Vert ks → ℕ)
    (hbound : ∀ v, f v < ks.sum)
    (hinj : Function.Injective f)
    (hdiff : Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ)) :
    HasGDL ks := by
  let g : Vert ks → Fin (Fintype.card (Vert ks)) :=
    fun v => ⟨f v, by rw [card_vert]; exact hbound v⟩
  have hg : Function.Injective g := fun u v h => hinj (congrArg Fin.val h)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩
  refine ⟨Equiv.ofBijective g hbij, ?_⟩
  intro u v h
  exact hdiff h

lemma nat_of_hasGDL {ks : List ℕ} (h : HasGDL ks) :
    ∃ f : Vert ks → ℕ, (∀ v, f v < ks.sum) ∧ Function.Injective f ∧
      Function.Injective fun v => (f (next v) : ℤ) - (f v : ℕ) := by
  rcases h with ⟨e, he⟩
  refine ⟨fun v => (e v : ℕ), ?_, ?_, ?_⟩
  · intro v; rw [← card_vert]; exact (e v).isLt
  · intro u v huv; exact e.injective (Fin.ext huv)
  · exact he

lemma finRotate_val {n : ℕ} (j : Fin n) :
    (finRotate n j : ℕ) = if j.1 + 1 < n then j.1 + 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    cases m with
    | zero =>
      simp
    | succ m' =>
      rw [finRotate_apply, Fin.val_add_one]
      have hj : j.1 < m' + 2 := j.2
      by_cases h : j.1 + 1 < m' + 2
      · rw [if_pos h]
        have hne : j ≠ Fin.last (m' + 1) := by
          intro heq
          have : j.1 = m' + 1 := by simpa [Fin.val_last] using congrArg Fin.val heq
          omega
        rw [if_neg hne]
      · rw [if_neg h]
        have heq : j = Fin.last (m' + 1) := Fin.ext (by simp [Fin.val_last]; omega)
        rw [if_pos heq]

lemma finRotate_cast {m n : ℕ} (h : m = n) (j : Fin m) :
    (finRotate m j).cast h = finRotate n (j.cast h) := by
  subst h; rfl

lemma perm_equiv {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) :
    ∃ e : Fin ks₁.length ≃ Fin ks₂.length, ∀ i, ks₂[e i] = ks₁[i] := by
  induction hp with
  | nil =>
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      (finSuccEquiv l₁.length).trans
        ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm)
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp [e']
    · intro j
      simp only [e', Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv_symm_some, Fin.getElem_fin, Fin.val_succ,
        List.getElem_cons_succ]
      exact he j
  | swap x y l =>
    let i0 : Fin (y :: x :: l).length := ⟨0, by simp⟩
    let i1 : Fin (y :: x :: l).length := ⟨1, by simp⟩
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap i0 i1
    refine ⟨e, fun i => ?_⟩
    rcases i with ⟨n, hn⟩
    match n with
    | 0 =>
      have h : (e ⟨0, hn⟩).1 = 1 := congrArg Fin.val (Equiv.swap_apply_left i0 i1)
      simp only [Fin.getElem_fin, h]; rfl
    | 1 =>
      have h : (e ⟨1, hn⟩).1 = 0 := congrArg Fin.val (Equiv.swap_apply_right i0 i1)
      simp only [Fin.getElem_fin, h]; rfl
    | n + 2 =>
      have h0 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ i0 := by
        intro h; have := congrArg Fin.val h; simp [i0] at this
      have h1 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ i1 := by
        intro h; have := congrArg Fin.val h; simp [i1] at this
      have h : (e ⟨n + 2, hn⟩).1 = n + 2 := congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
      simp only [Fin.getElem_fin, h]; rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i => by simp [he₂, he₁]⟩

lemma hasGDL_perm {ks₁ ks₂ : List ℕ} (hp : ks₁.Perm ks₂) (h : HasGDL ks₁) :
    HasGDL ks₂ := by
  rcases nat_of_hasGDL h with ⟨f, hbound, hinj, hdiff⟩
  rcases perm_equiv hp.symm with ⟨e, he⟩
  let V : Vert ks₂ → Vert ks₁ := fun v => ⟨e v.1, v.2.cast (he v.1).symm⟩
  have hV_inj : Function.Injective V := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hi : e i₁ = e i₂ := congrArg Sigma.fst hEq
    have hi' : i₁ = i₂ := e.injective hi
    subst hi'
    have hj : j₁.cast (he i₁).symm = j₂.cast (he i₁).symm := eq_of_heq (Sigma.mk.inj hEq).2
    have hj' : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hj)
    subst hj'; rfl
  have hV_next : ∀ v, V (next v) = next (V v) := by
    intro ⟨i, j⟩
    simp only [V, next]
    exact Sigma.ext rfl (heq_of_eq (finRotate_cast (he i).symm j))
  refine hasGDL_of_nat (fun v => f (V v)) ?_ (hinj.comp hV_inj) ?_
  · intro v
    rw [← hp.sum_eq]
    exact hbound (V v)
  · intro u v huv
    apply hV_inj
    apply hdiff
    simpa [hV_next] using huv

end C5TriGDL

namespace C5TriGDL

open OMA.S_arxiv_1908_11300

/-!
Long-circuit layers whose closing difference is any small value `±c`. The block
machinery below is adapted from the accepted reduction arxiv-1908.11300.R1.H1.R4.
-/

private theorem block_unused {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m q : ℕ) (a : ℕ → ℕ) (b : ℕ → ℤ)
    (aBelow : ∀ {j}, j < 2*m+1 → a j < ks.sum + 2*m + 1)
    (aOutside : ∀ {j}, j < 2*m+1 → a j ≤ m ∨ ks.sum + m < a j)
    (aInject : ∀ {i j}, i < 2*m+1 → j < 2*m+1 → a i = a j → i = j)
    (step : ∀ {j}, j < 2*m+1 →
      (a (if j+1 < 2*m+1 then j+1 else 0) : ℤ) - (a j : ℕ) = b j)
    (bBand : ∀ {j}, j < 2*m+1 →
      b j = -(q : ℤ) ∨ b j < -(ks.sum : ℤ) ∨ (ks.sum : ℤ) < b j)
    (bInject : ∀ {i j}, i < 2*m+1 → j < 2*m+1 → b i = b j → i = j)
    (missing : ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ -(q : ℤ)) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ s : ℤ, s ≠ -(q : ℤ) → s.natAbs ≤ ks.sum →
        (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) →
        ∀ v, (g (next v) : ℤ) - (g v : ℕ) ≠ s := by
  let n := ks.sum
  let front (j : Fin (2*m+1)) : Vert ((2*m+1)::ks) := ⟨⟨0, by simp⟩, j⟩
  let lift (v : Vert ks) : Vert ((2*m+1)::ks) := ⟨v.1.succ, v.2⟩
  have vertexCases (v : Vert ((2*m+1)::ks)) :
      (∃ j, v = front j) ∨ (∃ w, v = lift w) := by
    rcases v with ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero => exact Or.inl ⟨j, rfl⟩
    | succ i => exact Or.inr ⟨⟨⟨i, by simpa using hi⟩, j⟩, rfl⟩
  let g : Vert ((2*m+1)::ks) → ℕ := fun ⟨⟨i, hi⟩, j⟩ =>
    match i with
    | 0 => a j.val
    | i+1 => f ⟨⟨i, by simpa using hi⟩, j⟩ + (m+1)
  have gFront (j : Fin (2*m+1)) : g (front j) = a j.val := rfl
  have gLift (v : Vert ks) : g (lift v) = f v + (m+1) := by
    rcases v with ⟨⟨i, hi⟩, j⟩
    rfl
  have diffFront (j : Fin (2*m+1)) :
      (g (next (front j)) : ℤ) - (g (front j) : ℕ) = b j.val := by
    have eq : next (front j) = front (finRotate (2*m+1) j) := rfl
    rw [eq, gFront, gFront, C5TriGDL.finRotate_val]
    exact step j.isLt
  have diffLift (v : Vert ks) :
      (g (next (lift v)) : ℤ) - (g (lift v) : ℕ) =
        (f (next v) : ℤ) - (f v : ℕ) := by
    have eq : next (lift v) = lift (next v) := by rcases v with ⟨⟨i, hi⟩, j⟩; rfl
    rw [eq, gLift, gLift]
    omega
  have oldBand (v : Vert ks) :
      -(n : ℤ) < (f (next v) : ℤ) - (f v : ℕ) ∧ (f (next v) : ℤ) - (f v : ℕ) < (n : ℤ) := by
    have hv := bf v
    have hw := bf (next v)
    omega
  have diffDisjoint (i : Fin (2*m+1)) (v : Vert ks) :
      b i.val ≠ (f (next v) : ℤ) - (f v : ℕ) := by
    intro eq
    have hOld := oldBand v
    rcases bBand i.isLt with h | h | h
    · exact missing v (eq.symm.trans h)
    · omega
    · omega
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro v
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · rw [gFront, List.sum_cons]
      have h := aBelow i.isLt
      omega
    · rw [gLift, List.sum_cons]
      have h := bf u
      omega
  · intro v w eq
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases vertexCases w with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · rw [gFront, gFront] at eq
      exact congrArg front (Fin.ext (aInject i.isLt j.isLt eq))
    · rw [gFront, gLift] at eq
      have h := bf z
      rcases aOutside i.isLt with h' | h' <;> omega
    · rw [gLift, gFront] at eq
      have h := bf u
      rcases aOutside j.isLt with h' | h' <;> omega
    · rw [gLift, gLift] at eq
      exact congrArg lift (jf (by omega))
  · intro v w eq
    dsimp only at eq
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases vertexCases w with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · rw [diffFront, diffFront] at eq
      exact congrArg front (Fin.ext (bInject i.isLt j.isLt eq))
    · rw [diffFront, diffLift] at eq
      exact (diffDisjoint i z eq).elim
    · rw [diffLift, diffFront] at eq
      exact (diffDisjoint j u eq.symm).elim
    · rw [diffLift, diffLift] at eq
      exact congrArg lift (df eq)
  · intro s hs hsn hf v hv
    rcases vertexCases v with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · rw [diffFront] at hv
      rcases Int.natAbs_eq s with e | e <;> rcases bBand i.isLt with h | h | h <;> omega
    · rw [diffLift] at hv
      exact hf u hv


private theorem reflected {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ))) :
    ∃ r : Vert ks → ℕ, (∀ v, r v < ks.sum) ∧ Function.Injective r ∧
      Function.Injective (fun v => (r (next v) : ℤ) - (r v : ℕ)) ∧
      ∀ v, (r (next v) : ℤ) - (r v : ℕ) = -((f (next v) : ℤ) - (f v : ℕ)) := by
  let r (v : Vert ks) := ks.sum - 1 - f v
  have flip (v : Vert ks) :
      (r (next v) : ℤ) - (r v : ℕ) = -((f (next v) : ℤ) - (f v : ℕ)) := by
    have h := bf v
    have h' := bf (next v)
    dsimp only [r]
    omega
  refine ⟨r, ?_, ?_, ?_, flip⟩
  · intro v
    have h := bf v
    dsimp only [r]
    omega
  · intro u v eq
    have h := bf u
    have h' := bf v
    apply jf
    dsimp only [r] at eq
    omega
  · intro u v eq
    apply df
    dsimp only at eq ⊢
    rw [flip u, flip v] at eq
    omega

/-- A layer closing with `-c` around a labelling without the difference `-c`;
lows in the order `L`, highs `n+m+1+P t`. -/
private theorem layer_neg {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m c : ℕ) (hcn : c ≤ ks.sum) (L P : ℕ → ℕ)
    (hL0 : L 0 = 0) (hLm : L m = c) (hLle : ∀ t ≤ m, L t ≤ m)
    (hLinj : ∀ t ≤ m, ∀ t' ≤ m, L t = L t' → t = t')
    (hPlt : ∀ t < m, P t < m) (hPinj : ∀ t < m, ∀ t' < m, P t = P t' → t = t')
    (hup : ∀ t < m, ∀ t' < m, P t + L t' = P t' + L t → t = t')
    (hdn : ∀ t < m, ∀ t' < m, L (t+1) + P t' = L (t'+1) + P t → t = t')
    (missing : ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ -(c : ℤ)) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ s : ℤ, s ≠ -(c : ℤ) → s.natAbs ≤ ks.sum →
        (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) →
        ∀ v, (g (next v) : ℤ) - (g v : ℕ) ≠ s := by
  let n := ks.sum
  let a (j : ℕ) : ℕ := if j % 2 = 0 then L (j / 2) else n + m + 1 + P (j / 2)
  let b (j : ℕ) : ℤ := (a (if j+1 < 2*m+1 then j+1 else 0) : ℤ) - (a j : ℕ)
  have aEven {j : ℕ} (h : j % 2 = 0) : a j = L (j / 2) := if_pos h
  have aOdd {j : ℕ} (h : j % 2 = 1) : a j = n + m + 1 + P (j / 2) := if_neg (by omega)
  have form (j : ℕ) : ∃ t, j = 2*t ∨ j = 2*t+1 := ⟨j/2, by omega⟩
  have aBelow {j : ℕ} (hj : j < 2*m+1) : a j < n + 2*m + 1 := by
    obtain ⟨t, rfl | rfl⟩ := form j
    · rw [aEven (by omega)]
      have := hLle (2*t/2) (by omega)
      omega
    · rw [aOdd (by omega)]
      have := hPlt ((2*t+1)/2) (by omega)
      omega
  have aOutside {j : ℕ} (hj : j < 2*m+1) : a j ≤ m ∨ n + m < a j := by
    obtain ⟨t, rfl | rfl⟩ := form j
    · rw [aEven (by omega)]
      exact Or.inl (hLle _ (by omega))
    · rw [aOdd (by omega)]
      omega
  have aInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1) (eq : a i = a j) : i = j := by
    obtain ⟨t, rfl | rfl⟩ := form i <;> obtain ⟨t', rfl | rfl⟩ := form j
    · rw [aEven (by omega), aEven (by omega)] at eq
      have := hLinj _ (by omega) _ (by omega) eq
      omega
    · rw [aEven (by omega), aOdd (by omega)] at eq
      have := hLle (2*t/2) (by omega)
      omega
    · rw [aOdd (by omega), aEven (by omega)] at eq
      have := hLle (2*t'/2) (by omega)
      omega
    · rw [aOdd (by omega), aOdd (by omega)] at eq
      have := hPinj ((2*t+1)/2) (by omega) ((2*t'+1)/2) (by omega) (by omega)
      omega
  have bLast : b (2*m) = -(c : ℤ) := by
    simp only [b, if_neg (show ¬ 2*m+1 < 2*m+1 by omega)]
    rw [aEven (by omega : 0 % 2 = 0), aEven (by omega : (2*m) % 2 = 0),
      show 0/2 = 0 by rfl, show 2*m/2 = m by omega, hL0, hLm]
    simp
  have bUp {t : ℕ} (ht : t < m) : b (2*t) = (n : ℤ) + m + 1 + P t - L t := by
    simp only [b, if_pos (show 2*t+1 < 2*m+1 by omega)]
    rw [aOdd (by omega : (2*t+1) % 2 = 1), aEven (by omega : (2*t) % 2 = 0),
      show (2*t+1)/2 = t by omega, show 2*t/2 = t by omega]
    omega
  have bDown {t : ℕ} (ht : t < m) : b (2*t+1) = (L (t+1) : ℤ) - (n + m + 1 + P t) := by
    simp only [b, if_pos (show 2*t+1+1 < 2*m+1 by omega)]
    rw [aEven (by omega : (2*t+1+1) % 2 = 0), aOdd (by omega : (2*t+1) % 2 = 1),
      show (2*t+1+1)/2 = t+1 by omega, show (2*t+1)/2 = t by omega]
    omega
  have bForm {j : ℕ} (hj : j < 2*m+1) :
      (j = 2*m ∧ b j = -(c : ℤ)) ∨
      (∃ t < m, j = 2*t ∧ b j = (n : ℤ) + m + 1 + P t - L t) ∨
      (∃ t < m, j = 2*t+1 ∧ b j = (L (t+1) : ℤ) - (n + m + 1 + P t)) := by
    obtain ⟨t, rfl | rfl⟩ := form j
    · by_cases h : t = m
      · subst h; exact Or.inl ⟨rfl, bLast⟩
      · exact Or.inr (Or.inl ⟨t, by omega, rfl, bUp (by omega)⟩)
    · exact Or.inr (Or.inr ⟨t, by omega, rfl, bDown (by omega)⟩)
  have bBand {j : ℕ} (hj : j < 2*m+1) :
      b j = -(c : ℤ) ∨ b j < -(n : ℤ) ∨ (n : ℤ) < b j := by
    rcases bForm hj with ⟨_, h⟩ | ⟨t, ht, _, h⟩ | ⟨t, ht, _, h⟩
    · exact Or.inl h
    · have := hLle t (by omega)
      right; right; rw [h]; omega
    · have := hLle (t+1) (by omega)
      right; left; rw [h]; omega
  have bInject {i j : ℕ} (hi : i < 2*m+1) (hj : j < 2*m+1) (eq : b i = b j) : i = j := by
    have hcm : c ≤ m := hLm ▸ hLle m le_rfl
    have hcn' := hcn
    rcases bForm hi with ⟨ei, hi'⟩ | ⟨t, ht, ei, hi'⟩ | ⟨t, ht, ei, hi'⟩ <;>
      rcases bForm hj with ⟨ej, hj'⟩ | ⟨t', ht', ej, hj'⟩ | ⟨t', ht', ej, hj'⟩ <;>
      rw [hi', hj'] at eq
    · omega
    · have := hLle t' (by omega); omega
    · have := hLle (t'+1) (by omega); omega
    · have := hLle t (by omega); omega
    · have := hup t ht t' ht' (by omega); omega
    · have := hLle t (by omega); have := hLle (t'+1) (by omega); omega
    · have := hLle (t+1) (by omega); omega
    · have := hLle t' (by omega); have := hLle (t+1) (by omega); omega
    · have := hdn t ht t' ht' (by omega); omega
  exact block_unused f bf jf df m c a b aBelow aOutside aInject (fun _ => rfl) bBand bInject
    missing

/-- Orders of the low and high labels for any closing value `1 ≤ c ≤ m`. -/
private theorem order_exists (m c : ℕ) (hc : 0 < c) (hcm : c ≤ m) :
    ∃ L P : ℕ → ℕ, L 0 = 0 ∧ L m = c ∧ (∀ t ≤ m, L t ≤ m) ∧
      (∀ t ≤ m, ∀ t' ≤ m, L t = L t' → t = t') ∧
      (∀ t < m, P t < m) ∧ (∀ t < m, ∀ t' < m, P t = P t' → t = t') ∧
      (∀ t < m, ∀ t' < m, P t + L t' = P t' + L t → t = t') ∧
      (∀ t < m, ∀ t' < m, L (t+1) + P t' = L (t'+1) + P t → t = t') := by
  by_cases hp : c % 2 = m % 2
  · refine ⟨fun t => if t < c then t else if t < m then t+1 else c, fun t => m - 1 - t,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hc]
    · simp only; split_ifs <;> omega
    · intro t ht; simp only; split_ifs <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht; simp only; omega
    · intro t ht t' ht' h; simp only at h; omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
  by_cases h2 : 2 ≤ c
  · refine ⟨fun t => if t + 2 ≤ c then t else if t + 2 ≤ m then t + 2
      else if t + 1 = m then c - 1 else c, fun t => m - 1 - t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only; split_ifs <;> omega
    · simp only; split_ifs <;> omega
    · intro t ht; simp only; split_ifs <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht; simp only; omega
    · intro t ht t' ht' h; simp only at h; omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
  · refine ⟨fun t => if t = 0 then 0 else m + 1 - t, fun t => t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp only; split_ifs <;> omega
    · intro t ht; simp only; split_ifs <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht; simp only; omega
    · intro t ht t' ht' h; simp only at h; omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega
    · intro t ht t' ht' h; simp only at h; split_ifs at h <;> omega

/-- A layer closing with the signed value `s`, `1 ≤ |s| ≤ m`, around a labelling
that does not use `s`. Every other small unused value stays unused. -/
private theorem layer_signed {ks : List ℕ} (f : Vert ks → ℕ)
    (bf : ∀ v, f v < ks.sum) (jf : Function.Injective f)
    (df : Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)))
    (m : ℕ) (s : ℤ) (hs : 1 ≤ s.natAbs) (hsm : s.natAbs ≤ m) (hsn : s.natAbs ≤ ks.sum)
    (free : ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) :
    ∃ g : Vert ((2*m+1)::ks) → ℕ,
      (∀ v, g v < ((2*m+1)::ks).sum) ∧ Function.Injective g ∧
      Function.Injective (fun v => (g (next v) : ℤ) - (g v : ℕ)) ∧
      ∀ t : ℤ, t ≠ s → t.natAbs ≤ ks.sum →
        (∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ t) →
        ∀ v, (g (next v) : ℤ) - (g v : ℕ) ≠ t := by
  obtain ⟨L, P, hL0, hLm, hLle, hLinj, hPlt, hPinj, hup, hdn⟩ :=
    order_exists m s.natAbs (by omega) hsm
  rcases Int.natAbs_eq s with hpos | hneg
  · -- closing `+c`: reflect, close with `-c`, reflect back
    obtain ⟨r, br, jr, dr, rflip⟩ := reflected f bf jf df
    obtain ⟨g', bg', jg', dg', keep⟩ := layer_neg r br jr dr m s.natAbs hsn L P
      hL0 hLm hLle hLinj hPlt hPinj hup hdn
      (fun v hv => free v (by rw [rflip] at hv; omega))
    obtain ⟨g, bg, jg, dg, gflip⟩ := reflected g' bg' jg' dg'
    refine ⟨g, bg, jg, dg, ?_⟩
    intro t ht htn hft v hv
    rw [gflip] at hv
    exact keep (-t) (by omega) (by simpa using htn)
      (fun u hu => hft u (by rw [rflip] at hu; omega)) v (by omega)
  · obtain ⟨g, bg, jg, dg, keep⟩ := layer_neg f bf jf df m s.natAbs hsn L P
      hL0 hLm hLle hLinj hPlt hPinj hup hdn (fun v hv => free v (by omega))
    exact ⟨g, bg, jg, dg, fun t ht htn hft => keep t (by omega) htn hft⟩

/-- Wrap long circuits around a core, each closing with its own unused value. -/
private theorem wrap_signed (ks0 : List ℕ) (f0 : Vert ks0 → ℕ)
    (b0 : ∀ v, f0 v < ks0.sum) (j0 : Function.Injective f0)
    (d0 : Function.Injective (fun v => (f0 (next v) : ℤ) - (f0 v : ℕ))) :
    ∀ entries : List (ℕ × ℤ), (entries.map Prod.snd).Nodup →
      (∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1 ∧ p.2.natAbs ≤ ks0.sum ∧
        ∀ v, (f0 (next v) : ℤ) - (f0 v : ℕ) ≠ p.2) →
      ∃ f : Vert ((entries.map fun p : ℕ × ℤ => 2 * p.1 + 1) ++ ks0) → ℕ,
        (∀ v, f v < ((entries.map fun p : ℕ × ℤ => 2 * p.1 + 1) ++ ks0).sum) ∧
        Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
        ∀ t : ℤ, t ∉ entries.map Prod.snd → t.natAbs ≤ ks0.sum →
          (∀ v, (f0 (next v) : ℤ) - (f0 v : ℕ) ≠ t) →
          ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ t := by
  intro entries
  induction entries with
  | nil =>
    intro _ _
    exact ⟨f0, b0, j0, d0, fun t _ _ h => h⟩
  | cons p rest ih =>
    intro hnd hp
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨f, bf, jf, df, ff⟩ := ih hnd.2 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    obtain ⟨h1, hm, hn, hfree⟩ := hp p List.mem_cons_self
    have hsum : ks0.sum ≤ ((rest.map fun p : ℕ × ℤ => 2 * p.1 + 1) ++ ks0).sum := by
      rw [List.sum_append]; omega
    obtain ⟨g, bg, jg, dg, fg⟩ := layer_signed f bf jf df p.1 p.2 h1 hm (by omega)
      (ff p.2 hnd.1 hn hfree)
    refine ⟨g, bg, jg, dg, ?_⟩
    intro t hnot htn hft
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    exact fg t hnot.1 (by omega) (ff t hnot.2 htn hft)

end C5TriGDL

namespace C5TriGDL

open OMA.S_arxiv_1908_11300

/-- A table `L i j` (pentagon `i`, position `j`) gives a labelling of `r` pentagons. -/
private theorem labelling_of_table (r : ℕ) (L : ℕ → ℕ → ℕ)
    (hlt : ∀ i < r, ∀ j < 5, L i j < 5 * r)
    (hinj : ∀ i < r, ∀ j < 5, ∀ i' < r, ∀ j' < 5, L i j = L i' j' → i = i' ∧ j = j')
    (hdinj : ∀ i < r, ∀ j < 5, ∀ i' < r, ∀ j' < 5,
      (L i ((j + 1) % 5) : ℤ) - L i j = (L i' ((j' + 1) % 5) : ℤ) - L i' j' → i = i' ∧ j = j')
    (S : ℤ → Prop) (hS : ∀ i < r, ∀ j < 5, ¬ S ((L i ((j + 1) % 5) : ℤ) - L i j)) :
    ∃ f : Vert (List.replicate r 5) → ℕ, (∀ v, f v < (List.replicate r 5).sum) ∧
      Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
      ∀ v, ¬ S ((f (next v) : ℤ) - (f v : ℕ)) := by
  have hsum : (List.replicate r 5).sum = 5 * r := by simp [List.sum_replicate, Nat.mul_comm]
  have h1 : ∀ v : Vert (List.replicate r 5), (v.1 : ℕ) < r := fun v => by
    have := v.1.isLt; simpa using this
  have h2 : ∀ v : Vert (List.replicate r 5), (v.2 : ℕ) < 5 := fun v => by
    have := v.2.isLt; simpa using this
  have hn : ∀ v : Vert (List.replicate r 5),
      ((next v).1 : ℕ) = v.1 ∧ ((next v).2 : ℕ) = ((v.2 : ℕ) + 1) % 5 := fun v => by
    refine ⟨rfl, ?_⟩
    show ((finRotate _ v.2 : Fin _) : ℕ) = _
    rw [C5TriGDL.finRotate_val]
    have := h2 v
    simp only [Fin.getElem_fin, List.getElem_replicate]
    split_ifs <;> omega
  have hext : ∀ v w : Vert (List.replicate r 5), (v.1 : ℕ) = w.1 → (v.2 : ℕ) = w.2 → v = w := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ e1 e2
    simp only at e1 e2
    subst e1; subst e2; rfl
  have hd : ∀ v : Vert (List.replicate r 5),
      ((L (next v).1 (next v).2 : ℕ) : ℤ) - (L v.1 v.2 : ℕ) =
        (L v.1 (((v.2 : ℕ) + 1) % 5) : ℤ) - L v.1 v.2 := fun v => by
    rw [(hn v).1, (hn v).2]
  refine ⟨fun v => L v.1 v.2, fun v => ?_, fun v w e => ?_, fun v w e => ?_, fun v => ?_⟩
  · rw [hsum]; exact hlt _ (h1 v) _ (h2 v)
  · obtain ⟨a, b⟩ := hinj _ (h1 v) _ (h2 v) _ (h1 w) _ (h2 w) e
    exact hext v w a b
  · simp only at e
    rw [hd v, hd w] at e
    obtain ⟨a, b⟩ := hdinj _ (h1 v) _ (h2 v) _ (h1 w) _ (h2 w) e
    exact hext v w a b
  · simp only
    rw [hd v]
    exact hS _ (h1 v) _ (h2 v)

/-! Affine cores of `r` pentagons with two end cycles changed so that `±1` stay free. -/

private theorem core_one_vals (r : ℕ) (hr : 5 ≤ r) (L : ℕ → ℕ → ℕ)
    (hL : ∀ i j, L i j =
      if i = 0 then
        (if j = 0 then r - 1 else if j = 1 then 4 * r - 1 else if j = 2 then r
          else if j = 3 then 2 * r - 1 else 2 * r + 1)
      else if i = r - 1 then
        (if j = 0 then 0 else if j = 1 then 2 * r else if j = 2 then 5 * r - 1
          else if j = 3 then 4 * r else 4 * r - 2)
      else
        (if j = 0 then 4 * r + i else if j = 1 then 4 * r - 2 - 2 * i else if j = 2 then r + i
          else if j = 3 then 2 * r + 1 + 2 * i else r - 1 - i))
    (i : ℕ) (hi : i < r) :
    (i = 0 ∧ L i 0 = r - 1 ∧ L i 1 = 4 * r - 1 ∧ L i 2 = r ∧ L i 3 = 2 * r - 1 ∧ L i 4 = 2 * r + 1) ∨
      (i = r - 1 ∧ L i 0 = 0 ∧ L i 1 = 2 * r ∧ L i 2 = 5 * r - 1 ∧ L i 3 = 4 * r ∧ L i 4 = 4 * r - 2) ∨
      (1 ≤ i ∧ i + 2 ≤ r ∧ L i 0 = 4 * r + i ∧ L i 1 = 4 * r - 2 - 2 * i ∧ L i 2 = r + i ∧ L i 3 = 2 * r + 1 + 2 * i ∧ L i 4 = r - 1 - i) := by
  simp only [hL, Nat.succ_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  split_ifs <;> omega

set_option maxHeartbeats 8000000 in
private theorem core_one (r : ℕ) (hr : 5 ≤ r) (hr3 : r % 3 = 1) (L : ℕ → ℕ → ℕ)
    (hL : ∀ i j, L i j =
      if i = 0 then
        (if j = 0 then r - 1 else if j = 1 then 4 * r - 1 else if j = 2 then r
          else if j = 3 then 2 * r - 1 else 2 * r + 1)
      else if i = r - 1 then
        (if j = 0 then 0 else if j = 1 then 2 * r else if j = 2 then 5 * r - 1
          else if j = 3 then 4 * r else 4 * r - 2)
      else
        (if j = 0 then 4 * r + i else if j = 1 then 4 * r - 2 - 2 * i else if j = 2 then r + i
          else if j = 3 then 2 * r + 1 + 2 * i else r - 1 - i)) :
    (∀ i < r, ∀ j < 5, L i j < 5 * r) ∧
    (∀ i < r, ∀ j < 5, ∀ i' < r, ∀ j' < 5, L i j = L i' j' → i = i' ∧ j = j') ∧
    (∀ i < r, ∀ j < 5, ∀ i' < r, ∀ j' < 5,
      (L i ((j + 1) % 5) : ℤ) - L i j = (L i' ((j' + 1) % 5) : ℤ) - L i' j' → i = i' ∧ j = j') ∧
    (∀ i < r, ∀ j < 5, ∀ s : ℤ, (L i ((j + 1) % 5) : ℤ) - L i j = s →
      s ≠ 1 ∧ s ≠ -1 ∧ ¬ (3 ≤ s ∧ s + 2 ≤ (r : ℤ)) ∧
        ¬ (s + 3 ≤ 0 ∧ 2 ≤ s + r ∧ s % 3 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    rcases core_one_vals r hr L hL i hi with h | h | h <;> interval_cases j <;> omega
  · intro i hi j hj i' hi' j' hj' e
    rcases core_one_vals r hr L hL i hi with h | h | h <;>
      rcases core_one_vals r hr L hL i' hi' with h' | h' | h' <;>
      interval_cases j <;> interval_cases j' <;> omega
  · intro i hi j hj i' hi' j' hj' e
    rcases core_one_vals r hr L hL i hi with h | h | h <;>
      rcases core_one_vals r hr L hL i' hi' with h' | h' | h' <;>
      interval_cases j <;> interval_cases j' <;> simp only [Nat.reduceAdd, Nat.reduceMod] at e <;>
      omega
  · intro i hi j hj s e
    rcases core_one_vals r hr L hL i hi with h | h | h <;>
      interval_cases j <;> simp only [Nat.reduceAdd, Nat.reduceMod] at e <;> omega

private theorem core_two_vals (r : ℕ) (hr : 5 ≤ r) (L : ℕ → ℕ → ℕ)
    (hL : ∀ i j, L i j =
      if i = 0 then
        (if j = 0 then r - 1 else if j = 1 then 4 * r - 1 else if j = 2 then 5 * r - 1
          else if j = 3 then 2 * r else 4 * r)
      else if i = r - 1 then
        (if j = 0 then 0 else if j = 1 then 2 * r - 1 else if j = 2 then 2 * r + 1
          else if j = 3 then r else 4 * r - 2)
      else
        (if j = 0 then i else if j = 1 then 5 * r - 1 - i else if j = 2 then 2 * r + 1 + 2 * i
          else if j = 3 then 2 * r - 1 - i else 4 * r - 2 - 2 * i))
    (i : ℕ) (hi : i < r) :
    (i = 0 ∧ L i 0 = r - 1 ∧ L i 1 = 4 * r - 1 ∧ L i 2 = 5 * r - 1 ∧ L i 3 = 2 * r ∧ L i 4 = 4 * r) ∨
      (i = r - 1 ∧ L i 0 = 0 ∧ L i 1 = 2 * r - 1 ∧ L i 2 = 2 * r + 1 ∧ L i 3 = r ∧ L i 4 = 4 * r - 2) ∨
      (1 ≤ i ∧ i + 2 ≤ r ∧ L i 0 = i ∧ L i 1 = 5 * r - 1 - i ∧ L i 2 = 2 * r + 1 + 2 * i ∧ L i 3 = 2 * r - 1 - i ∧ L i 4 = 4 * r - 2 - 2 * i) := by
  simp only [hL, Nat.succ_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
  split_ifs <;> omega

set_option maxHeartbeats 8000000 in
private theorem core_two (r : ℕ) (hr : 5 ≤ r) (hr3 : r % 3 = 2) (L : ℕ → ℕ → ℕ)
    (hL : ∀ i j, L i j =
      if i = 0 then
        (if j = 0 then r - 1 else if j = 1 then 4 * r - 1 else if j = 2 then 5 * r - 1
          else if j = 3 then 2 * r else 4 * r)
      else if i = r - 1 then
        (if j = 0 then 0 else if j = 1 then 2 * r - 1 else if j = 2 then 2 * r + 1
          else if j = 3 then r else 4 * r - 2)
      else
        (if j = 0 then i else if j = 1 then 5 * r - 1 - i else if j = 2 then 2 * r + 1 + 2 * i
          else if j = 3 then 2 * r - 1 - i else 4 * r - 2 - 2 * i)) :
    (∀ i < r, ∀ j < 5, L i j < 5 * r) ∧
    (∀ i < r, ∀ j < 5, ∀ i' < r, ∀ j' < 5, L i j = L i' j' → i = i' ∧ j = j') ∧
    (∀ i < r, ∀ j < 5, ∀ i' < r, ∀ j' < 5,
      (L i ((j + 1) % 5) : ℤ) - L i j = (L i' ((j' + 1) % 5) : ℤ) - L i' j' → i = i' ∧ j = j') ∧
    (∀ i < r, ∀ j < 5, ∀ s : ℤ, (L i ((j + 1) % 5) : ℤ) - L i j = s →
      s ≠ 1 ∧ s ≠ -1 ∧ s ≠ -2 ∧ ¬ (3 ≤ s ∧ s + 1 ≤ (r : ℤ)) ∧
        ¬ (s + 3 ≤ 0 ∧ 2 ≤ s + r ∧ s % 3 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    rcases core_two_vals r hr L hL i hi with h | h | h <;> interval_cases j <;> omega
  · intro i hi j hj i' hi' j' hj' e
    rcases core_two_vals r hr L hL i hi with h | h | h <;>
      rcases core_two_vals r hr L hL i' hi' with h' | h' | h' <;>
      interval_cases j <;> interval_cases j' <;> omega
  · intro i hi j hj i' hi' j' hj' e
    rcases core_two_vals r hr L hL i hi with h | h | h <;>
      rcases core_two_vals r hr L hL i' hi' with h' | h' | h' <;>
      interval_cases j <;> interval_cases j' <;> simp only [Nat.reduceAdd, Nat.reduceMod] at e <;>
      omega
  · intro i hi j hj s e
    rcases core_two_vals r hr L hL i hi with h | h | h <;>
      interval_cases j <;> simp only [Nat.reduceAdd, Nat.reduceMod] at e <;> omega

end C5TriGDL

namespace C5TriGDL

open OMA.S_arxiv_1908_11300

/-- A labelling of `r ≥ 5` pentagons leaving free every signed value `s` with
`s = ±1`, `3 ≤ s ≤ r - 2`, or `s = -3t` with `3 ≤ 3t ≤ r - 2`. -/
private theorem core_slots (r : ℕ) (hr : 5 ≤ r) :
    ∃ f : Vert (List.replicate r 5) → ℕ, (∀ v, f v < (List.replicate r 5).sum) ∧
      Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
      ∀ s : ℤ, (s = 1 ∨ s = -1 ∨ (3 ≤ s ∧ s + 2 ≤ (r : ℤ)) ∨
          (s + 3 ≤ 0 ∧ 2 ≤ s + (r : ℤ) ∧ s % 3 = 0)) →
        ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s := by
  have two : ∀ r : ℕ, 5 ≤ r → r % 3 = 2 →
      ∃ f : Vert (List.replicate r 5) → ℕ, (∀ v, f v < (List.replicate r 5).sum) ∧
        Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
        ∀ s : ℤ, (s = 1 ∨ s = -1 ∨ s = -2 ∨ (3 ≤ s ∧ s + 1 ≤ (r : ℤ)) ∨
            (s + 3 ≤ 0 ∧ 2 ≤ s + (r : ℤ) ∧ s % 3 = 0)) →
          ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s := by
    intro r hr h3
    obtain ⟨hlt, hinj, hdinj, hun⟩ := core_two r hr h3 (fun (i j : ℕ) =>
      if i = 0 then
        (if j = 0 then r - 1 else if j = 1 then 4 * r - 1 else if j = 2 then 5 * r - 1
          else if j = 3 then 2 * r else 4 * r)
      else if i = r - 1 then
        (if j = 0 then 0 else if j = 1 then 2 * r - 1 else if j = 2 then 2 * r + 1
          else if j = 3 then r else 4 * r - 2)
      else
        (if j = 0 then i else if j = 1 then 5 * r - 1 - i else if j = 2 then 2 * r + 1 + 2 * i
          else if j = 3 then 2 * r - 1 - i else 4 * r - 2 - 2 * i)) (fun _ _ => rfl)
    obtain ⟨f, bf, jf, df, sf⟩ := labelling_of_table r _ hlt hinj hdinj
      (fun s => s = 1 ∨ s = -1 ∨ s = -2 ∨ (3 ≤ s ∧ s + 1 ≤ (r : ℤ)) ∨
        (s + 3 ≤ 0 ∧ 2 ≤ s + (r : ℤ) ∧ s % 3 = 0))
      (fun i hi j hj hs => by have := hun i hi j hj _ rfl; omega)
    exact ⟨f, bf, jf, df, fun s hs v hv => sf v (hv ▸ hs)⟩
  by_cases h1 : r % 3 = 1
  · obtain ⟨hlt, hinj, hdinj, hun⟩ := core_one r hr h1 (fun (i j : ℕ) =>
      if i = 0 then
        (if j = 0 then r - 1 else if j = 1 then 4 * r - 1 else if j = 2 then r
          else if j = 3 then 2 * r - 1 else 2 * r + 1)
      else if i = r - 1 then
        (if j = 0 then 0 else if j = 1 then 2 * r else if j = 2 then 5 * r - 1
          else if j = 3 then 4 * r else 4 * r - 2)
      else
        (if j = 0 then 4 * r + i else if j = 1 then 4 * r - 2 - 2 * i else if j = 2 then r + i
          else if j = 3 then 2 * r + 1 + 2 * i else r - 1 - i)) (fun _ _ => rfl)
    obtain ⟨f, bf, jf, df, sf⟩ := labelling_of_table r _ hlt hinj hdinj
      (fun s => s = 1 ∨ s = -1 ∨ (3 ≤ s ∧ s + 2 ≤ (r : ℤ)) ∨
        (s + 3 ≤ 0 ∧ 2 ≤ s + (r : ℤ) ∧ s % 3 = 0))
      (fun i hi j hj hs => by have := hun i hi j hj _ rfl; omega)
    exact ⟨f, bf, jf, df, fun s hs v hv => sf v (hv ▸ hs)⟩
  by_cases h2 : r % 3 = 2
  · obtain ⟨f, bf, jf, df, sf⟩ := two r hr h2
    exact ⟨f, bf, jf, df, fun s hs => sf s (by omega)⟩
  -- `r ≡ 0 (mod 3)`: the core for `r - 1` and one pentagon closing with `-2`
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨f0, b0, j0, d0, s0⟩ := two k (by omega) (by omega)
  have hsum : (List.replicate k 5).sum = 5 * k := by
    simp [List.sum_replicate, Nat.mul_comm]
  obtain ⟨g, bg, jg, dg, keep⟩ := layer_signed f0 b0 j0 d0 2 (-2) (by decide) (by decide)
    (by rw [hsum]; omega) (s0 (-2) (by omega))
  refine ⟨g, bg, jg, dg, fun s hs => keep s (by omega) ?_ (s0 s (by omega))⟩
  rw [hsum]
  rcases Int.natAbs_eq s with e | e <;> omega

/-- The family: `r ≥ 5` pentagons and further odd circuits `C_{2m+1}` closing with
distinct free values `s`, `|s| ≤ m`. -/
private theorem family_hasGDL (ks : List ℕ)
    (h : ∃ (r : ℕ) (entries : List (ℕ × ℤ)), 5 ≤ r ∧
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate r 5) ∧
      (entries.map Prod.snd).Nodup ∧
      ∀ p ∈ entries, p.2.natAbs ≤ p.1 ∧
        (p.2 = 1 ∨ p.2 = -1 ∨ (3 ≤ p.2 ∧ p.2 + 2 ≤ (r : ℤ)) ∨
          (p.2 + 3 ≤ 0 ∧ 2 ≤ p.2 + (r : ℤ) ∧ p.2 % 3 = 0))) :
    HasGDL ks := by
  obtain ⟨r, entries, hr, hperm, hnd, hp⟩ := h
  obtain ⟨f0, b0, j0, d0, s0⟩ := core_slots r hr
  have hsum : (List.replicate r 5).sum = 5 * r := by
    simp [List.sum_replicate, Nat.mul_comm]
  obtain ⟨f, bf, jf, df, _⟩ := wrap_signed _ f0 b0 j0 d0 entries hnd (fun p hp' => by
    obtain ⟨hm, hs⟩ := hp p hp'
    refine ⟨?_, hm, ?_, s0 p.2 hs⟩
    · rcases Int.natAbs_eq p.2 with e | e <;> omega
    · rw [hsum]; rcases Int.natAbs_eq p.2 with e | e <;> omega)
  exact C5TriGDL.hasGDL_perm hperm.symm (C5TriGDL.hasGDL_of_nat f bf jf df)

end C5TriGDL

namespace C5TriGDL

open OMA.S_arxiv_1908_11300

private def offs : List ℕ → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | k :: ks, i + 1 => k + offs ks i

private def tlab (ks tbl : List ℕ) (v : Vert ks) : ℕ := tbl.getD (offs ks v.1 + v.2) 0

private def tdiff (ks tbl : List ℕ) (v : Vert ks) : ℤ :=
  (tlab ks tbl (next v) : ℤ) - (tlab ks tbl v : ℕ)

/-- A finite table certified by `decide` gives a labelling whose differences all have size
above `R`. -/
private theorem core_of_table (ks tbl : List ℕ) (R : ℕ)
    (h1 : ∀ v : Vert ks, tlab ks tbl v < ks.sum)
    (h2 : ∀ v w : Vert ks, tlab ks tbl v = tlab ks tbl w → v = w)
    (h3 : ∀ v w : Vert ks, tdiff ks tbl v = tdiff ks tbl w → v = w)
    (h4 : ∀ v : Vert ks, (R : ℤ) < |tdiff ks tbl v|) (h5 : R ≤ ks.sum) :
    ∃ f : Vert ks → ℕ, (∀ v, f v < ks.sum) ∧ Function.Injective f ∧
      Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
      (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ R → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
      R ≤ ks.sum := by
  refine ⟨tlab ks tbl, h1, fun v w e => h2 v w e, fun v w e => h3 v w e, ?_, h5⟩
  intro s hs1 hs2 v hv
  have := h4 v
  change (R : ℤ) < |(tlab ks tbl (next v) : ℤ) - (tlab ks tbl v : ℕ)| at this
  rw [hv, Int.abs_eq_natAbs] at this
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_0 : ∃ f : Vert [5, 7, 7] → ℕ, (∀ v, f v < List.sum [5, 7, 7]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 3 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    3 ≤ List.sum [5, 7, 7] := core_of_table [5, 7, 7] [8, 16, 7, 0, 12, 9, 13, 1, 11, 6, 17, 2, 3, 18, 4, 10, 15, 5, 14] 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_1 : ∃ f : Vert [9, 9] → ℕ, (∀ v, f v < List.sum [9, 9]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 3 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    3 ≤ List.sum [9, 9] := core_of_table [9, 9] [11, 3, 7, 13, 6, 14, 5, 10, 0, 9, 4, 17, 1, 16, 2, 12, 8, 15] 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_2 : ∃ f : Vert [5, 5, 5] → ℕ, (∀ v, f v < List.sum [5, 5, 5]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 2 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    2 ≤ List.sum [5, 5, 5] := core_of_table [5, 5, 5] [1, 5, 10, 0, 9, 8, 11, 6, 13, 2, 12, 3, 14, 7, 4] 2
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_3 : ∃ f : Vert [7, 7, 7] → ℕ, (∀ v, f v < List.sum [7, 7, 7]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 3 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    3 ≤ List.sum [7, 7, 7] := core_of_table [7, 7, 7] [10, 0, 6, 20, 13, 4, 15, 12, 1, 14, 2, 17, 11, 7, 5, 9, 16, 8, 18, 3, 19] 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_4 : ∃ f : Vert [5, 11] → ℕ, (∀ v, f v < List.sum [5, 11]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 3 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    3 ≤ List.sum [5, 11] := core_of_table [5, 11] [15, 8, 2, 12, 4, 10, 1, 13, 0, 7, 11, 6, 14, 3, 9, 5] 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_5 : ∃ f : Vert [3, 5, 5, 7] → ℕ, (∀ v, f v < List.sum [3, 5, 5, 7]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 3 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    3 ≤ List.sum [3, 5, 5, 7] := core_of_table [3, 5, 5, 7] [0, 6, 10, 14, 8, 15, 1, 9, 16, 4, 17, 13, 5, 11, 2, 12, 7, 19, 3, 18] 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_6 : ∃ f : Vert [11, 11] → ℕ, (∀ v, f v < List.sum [11, 11]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 4 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    4 ≤ List.sum [11, 11] := core_of_table [11, 11] [10, 0, 7, 21, 13, 6, 14, 2, 20, 9, 15, 11, 5, 18, 4, 16, 3, 12, 17, 8, 19, 1] 4
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_7 : ∃ f : Vert [13, 13] → ℕ, (∀ v, f v < List.sum [13, 13]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 5 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    5 ≤ List.sum [13, 13] := core_of_table [13, 13] [14, 0, 17, 7, 21, 10, 16, 1, 23, 5, 18, 6, 22, 15, 9, 20, 3, 13, 4, 25, 2, 11, 19, 12, 24, 8] 5
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_8 : ∃ f : Vert [5, 5, 9] → ℕ, (∀ v, f v < List.sum [5, 5, 9]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 3 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    3 ≤ List.sum [5, 5, 9] := core_of_table [5, 5, 9] [14, 10, 4, 12, 7, 8, 17, 6, 18, 3, 15, 5, 11, 2, 13, 0, 16, 9, 1] 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_9 : ∃ f : Vert [3, 5, 5] → ℕ, (∀ v, f v < List.sum [3, 5, 5]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 1 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    1 ≤ List.sum [3, 5, 5] := core_of_table [3, 5, 5] [3, 8, 5, 1, 9, 11, 0, 10, 6, 12, 4, 7, 2] 1
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_10 : ∃ f : Vert [15, 15] → ℕ, (∀ v, f v < List.sum [15, 15]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 6 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    6 ≤ List.sum [15, 15] := core_of_table [15, 15] [20, 11, 25, 8, 18, 3, 23, 13, 24, 5, 12, 28, 2, 27, 7, 1, 16, 0, 17, 9, 21, 10, 19, 6, 29, 4, 26, 14, 22, 15] 6
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_11 : ∃ f : Vert [5, 5, 5, 5] → ℕ, (∀ v, f v < List.sum [5, 5, 5, 5]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 4 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    4 ≤ List.sum [5, 5, 5, 5] := core_of_table [5, 5, 5, 5] [5, 12, 17, 6, 15, 7, 13, 0, 8, 19, 2, 14, 9, 3, 16, 4, 18, 10, 1, 11] 4
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_12 : ∃ f : Vert [17, 17] → ℕ, (∀ v, f v < List.sum [17, 17]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 7 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    7 ≤ List.sum [17, 17] := core_of_table [17, 17] [15, 27, 3, 22, 6, 21, 8, 24, 13, 31, 5, 16, 26, 9, 33, 11, 25, 0, 28, 14, 23, 4, 17, 2, 19, 7, 29, 20, 12, 32, 1, 30, 10, 18] 7
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_13 : ∃ f : Vert [7, 7, 7, 7] → ℕ, (∀ v, f v < List.sum [7, 7, 7, 7]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 5 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    5 ≤ List.sum [7, 7, 7, 7] := core_of_table [7, 7, 7, 7] [21, 14, 23, 10, 24, 4, 11, 17, 9, 27, 12, 6, 22, 0, 16, 5, 18, 8, 20, 3, 25, 19, 7, 15, 1, 26, 2, 13] 5
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_14 : ∃ f : Vert [3, 13] → ℕ, (∀ v, f v < List.sum [3, 13]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 3 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    3 ≤ List.sum [3, 13] := core_of_table [3, 13] [3, 14, 8, 10, 1, 13, 0, 6, 15, 7, 11, 4, 12, 2, 9, 5] 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_15 : ∃ f : Vert [19, 19] → ℕ, (∀ v, f v < List.sum [19, 19]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 7 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    7 ≤ List.sum [19, 19] := core_of_table [19, 19] [26, 13, 5, 23, 8, 24, 4, 30, 3, 35, 6, 28, 16, 27, 2, 14, 37, 19, 9, 33, 0, 29, 18, 32, 10, 20, 11, 36, 15, 34, 17, 1, 21, 7, 22, 31, 12, 25] 7
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_16 : ∃ f : Vert [5, 5, 5, 5, 7, 7] → ℕ, (∀ v, f v < List.sum [5, 5, 5, 5, 7, 7]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 5 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    5 ≤ List.sum [5, 5, 5, 5, 7, 7] := core_of_table [5, 5, 5, 5, 7, 7] [0, 26, 5, 23, 11, 9, 19, 6, 25, 16, 29, 4, 17, 24, 7, 20, 32, 22, 3, 14, 13, 27, 12, 28, 10, 18, 33, 8, 2, 31, 15, 1, 21, 30] 5
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_17 : ∃ f : Vert [3, 15] → ℕ, (∀ v, f v < List.sum [3, 15]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 3 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    3 ≤ List.sum [3, 15] := core_of_table [3, 15] [10, 1, 15, 11, 3, 7, 13, 6, 2, 12, 0, 9, 14, 8, 16, 5, 17, 4] 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_18 : ∃ f : Vert [21, 21] → ℕ, (∀ v, f v < List.sum [21, 21]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 8 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    8 ≤ List.sum [21, 21] := core_of_table [21, 21] [36, 5, 35, 9, 21, 4, 24, 13, 1, 37, 23, 2, 20, 30, 11, 34, 25, 3, 27, 40, 10, 26, 6, 22, 39, 14, 41, 18, 8, 19, 38, 0, 28, 12, 33, 15, 29, 16, 31, 7, 32, 17] 8
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_19 : ∃ f : Vert [3, 5, 5, 7, 7] → ℕ, (∀ v, f v < List.sum [3, 5, 5, 7, 7]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 4 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    4 ≤ List.sum [3, 5, 5, 7, 7] := core_of_table [3, 5, 5, 7, 7] [15, 8, 26, 12, 4, 17, 11, 21, 14, 22, 9, 16, 0, 23, 5, 25, 6, 1, 24, 2, 7, 13, 18, 3, 20, 10, 19] 4
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_20 : ∃ f : Vert [3, 7, 9] → ℕ, (∀ v, f v < List.sum [3, 7, 9]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 3 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    3 ≤ List.sum [3, 7, 9] := core_of_table [3, 7, 9] [4, 18, 10, 15, 5, 12, 8, 16, 7, 0, 9, 13, 1, 11, 6, 17, 2, 14, 3] 3
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem core_21 : ∃ f : Vert [3, 17] → ℕ, (∀ v, f v < List.sum [3, 17]) ∧
    Function.Injective f ∧ Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
    (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ 4 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
    4 ≤ List.sum [3, 17] := core_of_table [3, 17] [10, 17, 5, 8, 0, 11, 4, 19, 2, 16, 3, 13, 7, 15, 6, 12, 1, 14, 9, 18] 4
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

private theorem cat_core : ∀ c ∈ ([([5,7,7],3),([9,9],3),([5,5,5],2),([7,7,7],3),([5,11],3),([3,5,5,7],3),([11,11],4),([13,13],5),([5,5,9],3),([3,5,5],1),([15,15],6),([5,5,5,5],4),([17,17],7),([7,7,7,7],5),([3,13],3),([19,19],7),([5,5,5,5,7,7],5),([3,15],3),([21,21],8),([3,5,5,7,7],4),([3,7,9],3),([3,17],4)] : List (List ℕ × ℕ)),
    ∃ f : Vert c.1 → ℕ, (∀ v, f v < c.1.sum) ∧ Function.Injective f ∧
      Function.Injective (fun v => (f (next v) : ℤ) - (f v : ℕ)) ∧
      (∀ s : ℤ, 1 ≤ s.natAbs → s.natAbs ≤ c.2 → ∀ v, (f (next v) : ℤ) - (f v : ℕ) ≠ s) ∧
      c.2 ≤ c.1.sum := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hc
  · exact core_0
  · exact core_1
  · exact core_2
  · exact core_3
  · exact core_4
  · exact core_5
  · exact core_6
  · exact core_7
  · exact core_8
  · exact core_9
  · exact core_10
  · exact core_11
  · exact core_12
  · exact core_13
  · exact core_14
  · exact core_15
  · exact core_16
  · exact core_17
  · exact core_18
  · exact core_19
  · exact core_20
  · exact core_21

/-- The catalogue family: a small core from the list, plus odd circuits `C_{2m+1}` wrapped
around it, each closing with its own signed value `s`, `1 ≤ |s| ≤ min(m, R)`. -/
private theorem catalogue_hasGDL (ks : List ℕ)
    (h : ∃ c ∈ ([([5,7,7],3),([9,9],3),([5,5,5],2),([7,7,7],3),([5,11],3),([3,5,5,7],3),([11,11],4),([13,13],5),([5,5,9],3),([3,5,5],1),([15,15],6),([5,5,5,5],4),([17,17],7),([7,7,7,7],5),([3,13],3),([19,19],7),([5,5,5,5,7,7],5),([3,15],3),([21,21],8),([3,5,5,7,7],4),([3,7,9],3),([3,17],4)] : List (List ℕ × ℕ)), ∃ entries : List (ℕ × ℤ),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ c.1) ∧ (entries.map Prod.snd).Nodup ∧
      ∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1 ∧ p.2.natAbs ≤ c.2) : HasGDL ks := by
  obtain ⟨c, hc, entries, hperm, hnd, hp⟩ := h
  obtain ⟨f0, b0, j0, d0, u0, hR⟩ := cat_core c hc
  obtain ⟨f, bf, jf, df, _⟩ := wrap_signed _ f0 b0 j0 d0 entries hnd (fun p hp' => by
    obtain ⟨h1, h2, h3⟩ := hp p hp'
    exact ⟨h1, h2, by omega, u0 p.2 h1 h3⟩)
  exact C5TriGDL.hasGDL_perm hperm.symm (C5TriGDL.hasGDL_of_nat f bf jf df)

end C5TriGDL

namespace OMA.R_arxiv_1908_11300_R1_H1_R4_H2_R1

open OMA.S_arxiv_1908_11300

/-!
Proved here, for at most one triangle:
* the pentagon family: `r ≥ 5` pentagons plus odd circuits closing with distinct values
  `s ∈ {±1} ∪ [3, r - 2] ∪ {-3t : 3 ≤ 3t ≤ r - 2}`, `|s| ≤ m`;
* the catalogue family: one of 22 small cores (at most one triangle), each given by an explicit labelling whose
  differences all have size above its window `R` (listed with the core), plus odd circuits
  `C_{2m+1}` closing with distinct signed values `s`, `1 ≤ |s| ≤ min(m, R)`.
What is left: one triangle (`H1`) or none (`H2`), outside both families.
-/

/-- Exactly one triangle, outside the families. -/
def H1 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    ks.count 3 = 1 →
    (¬ ∃ (M : ℕ) (entries : List (ℕ × ℕ)),
      2 ≤ M ∧ ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ [2 * M + 1]) ∧
        (entries.map Prod.snd).Nodup ∧
        ∀ p ∈ entries, 0 < p.2 ∧ p.2 < M ∧ p.1 ≤ M ∧
          (p.2 = p.1 ∨ p.2 + 1 = p.1)) →
    (¬ ∃ (r : ℕ) (entries : List (ℕ × ℤ)), 5 ≤ r ∧
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate r 5) ∧
      (entries.map Prod.snd).Nodup ∧
      ∀ p ∈ entries, p.2.natAbs ≤ p.1 ∧
        (p.2 = 1 ∨ p.2 = -1 ∨ (3 ≤ p.2 ∧ p.2 + 2 ≤ (r : ℤ)) ∨
          (p.2 + 3 ≤ 0 ∧ 2 ≤ p.2 + (r : ℤ) ∧ p.2 % 3 = 0))) →
    (¬ ∃ c ∈ ([([5,7,7],3),([9,9],3),([5,5,5],2),([7,7,7],3),([5,11],3),([3,5,5,7],3),([11,11],4),([13,13],5),([5,5,9],3),([3,5,5],1),([15,15],6),([5,5,5,5],4),([17,17],7),([7,7,7,7],5),([3,13],3),([19,19],7),([5,5,5,5,7,7],5),([3,15],3),([21,21],8),([3,5,5,7,7],4),([3,7,9],3),([3,17],4)] : List (List ℕ × ℕ)), ∃ entries : List (ℕ × ℤ),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ c.1) ∧ (entries.map Prod.snd).Nodup ∧
      ∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1 ∧ p.2.natAbs ≤ c.2) →
    HasGDL ks

/-- No triangle, outside the families. -/
def H2 : Prop :=
  ∀ ks : List ℕ, 3 ≤ ks.length → (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) →
    ks.count 3 = 0 →
    (¬ ∃ (M : ℕ) (entries : List (ℕ × ℕ)),
      2 ≤ M ∧ ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ [2 * M + 1]) ∧
        (entries.map Prod.snd).Nodup ∧
        ∀ p ∈ entries, 0 < p.2 ∧ p.2 < M ∧ p.1 ≤ M ∧
          (p.2 = p.1 ∨ p.2 + 1 = p.1)) →
    (¬ ∃ (r : ℕ) (entries : List (ℕ × ℤ)), 5 ≤ r ∧
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate r 5) ∧
      (entries.map Prod.snd).Nodup ∧
      ∀ p ∈ entries, p.2.natAbs ≤ p.1 ∧
        (p.2 = 1 ∨ p.2 = -1 ∨ (3 ≤ p.2 ∧ p.2 + 2 ≤ (r : ℤ)) ∨
          (p.2 + 3 ≤ 0 ∧ 2 ≤ p.2 + (r : ℤ) ∧ p.2 % 3 = 0))) →
    (¬ ∃ c ∈ ([([5,7,7],3),([9,9],3),([5,5,5],2),([7,7,7],3),([5,11],3),([3,5,5,7],3),([11,11],4),([13,13],5),([5,5,9],3),([3,5,5],1),([15,15],6),([5,5,5,5],4),([17,17],7),([7,7,7,7],5),([3,13],3),([19,19],7),([5,5,5,5,7,7],5),([3,15],3),([21,21],8),([3,5,5,7,7],4),([3,7,9],3),([3,17],4)] : List (List ℕ × ℕ)), ∃ entries : List (ℕ × ℤ),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ c.1) ∧ (entries.map Prod.snd).Nodup ∧
      ∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1 ∧ p.2.natAbs ≤ c.2) →
    HasGDL ks

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R4.H2 := by
  intro h1 h2 ks hlen hodd hc hlay
  by_cases fam5 : ∃ (r : ℕ) (entries : List (ℕ × ℤ)), 5 ≤ r ∧
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ List.replicate r 5) ∧
      (entries.map Prod.snd).Nodup ∧
      ∀ p ∈ entries, p.2.natAbs ≤ p.1 ∧
        (p.2 = 1 ∨ p.2 = -1 ∨ (3 ≤ p.2 ∧ p.2 + 2 ≤ (r : ℤ)) ∨
          (p.2 + 3 ≤ 0 ∧ 2 ≤ p.2 + (r : ℤ) ∧ p.2 % 3 = 0))
  · exact C5TriGDL.family_hasGDL ks fam5
  by_cases cat : ∃ c ∈ ([([5,7,7],3),([9,9],3),([5,5,5],2),([7,7,7],3),([5,11],3),([3,5,5,7],3),([11,11],4),([13,13],5),([5,5,9],3),([3,5,5],1),([15,15],6),([5,5,5,5],4),([17,17],7),([7,7,7,7],5),([3,13],3),([19,19],7),([5,5,5,5,7,7],5),([3,15],3),([21,21],8),([3,5,5,7,7],4),([3,7,9],3),([3,17],4)] : List (List ℕ × ℕ)), ∃ entries : List (ℕ × ℤ),
      ks.Perm ((entries.map fun p => 2 * p.1 + 1) ++ c.1) ∧ (entries.map Prod.snd).Nodup ∧
      ∀ p ∈ entries, 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ p.1 ∧ p.2.natAbs ≤ c.2
  · exact C5TriGDL.catalogue_hasGDL ks cat
  by_cases one : ks.count 3 = 1
  · exact h1 ks hlen hodd one hlay fam5 cat
  · exact h2 ks hlen hodd (by omega) hlay fam5 cat

end OMA.R_arxiv_1908_11300_R1_H1_R4_H2_R1
