import OMAStatements.S_arxiv_2605_20383

open OMA.S_arxiv_2605_20383

namespace AffineCounterexample

def swap (a : ℤ) : ℤ := if a % 2 = 0 then a + 1 else a - 1

lemma swap_swap (a : ℤ) : swap (swap a) = a := by
  unfold swap
  split <;> split <;> omega

def w : AffinePermutation 2 where
  perm := ⟨swap, swap, swap_swap, swap_swap⟩
  periodic := by
    intro k
    change swap (k + 2) = swap k + 2
    unfold swap
    split <;> split <;> omega

lemma bound : displacementBound w = 2 := by decide

noncomputable abbrev idx (m : ℕ) := quotientIndices w (2 * (m : ℤ)) 0

lemma idx_mem (m : ℕ) (a : ℤ) :
    a ∈ idx m ↔ 1 ≤ a ∧ a ≤ 2 * (m : ℤ) + 1 ∧ a ≠ 2 * (m : ℤ) := by
  unfold idx quotientIndices
  simp only [Finset.mem_filter, Finset.mem_Icc, bound, zero_add]
  change (1 ≤ a ∧ a ≤ 2 * (m : ℤ) + 2) ∧ swap a ≤ 2 * (m : ℤ) ↔ _
  unfold swap
  split <;> omega

def phase (a : ℤ) : Fin 2 := if a % 2 = 0 then 0 else 1

lemma phase_even (a : ℤ) : phase (2 * a) = 0 := by
  unfold phase
  split <;> omega

lemma phase_odd (a : ℤ) : phase (2 * a + 1) = 1 := by
  unfold phase
  split <;> omega

lemma coord (a : ℤ) : a = 2 * (a / 2) + (phase a : ℕ) := by
  unfold phase
  split <;> simp <;> omega

lemma supported (η : CommonRadical w) (a b : ℤ) (h : b / 2 ≤ a / 2) :
    η.entry a b = 0 := by
  apply η.supported
  change ¬ (a < b ∧ swap a < swap b)
  unfold swap
  split <;> split <;> omega

lemma periodic_mul (η : CommonRadical w) (a b k : ℤ) :
    η.entry (a + 2 * k) (b + 2 * k) = η.entry a b := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show a + 2 * (↑k + 1 : ℤ) = a + 2 * k + 2 by push_cast; ring,
        show b + 2 * (↑k + 1 : ℤ) = b + 2 * k + 2 by push_cast; ring]
    exact (η.periodic _ _).trans ih
  | pred k ih =>
    have hh := η.periodic (a + 2 * (-↑k - 1)) (b + 2 * (-↑k - 1))
    change η.entry (a + 2 * (-↑k - 1) + 2) (b + 2 * (-↑k - 1) + 2) = _ at hh
    rw [show a + 2 * (-↑k - 1) + 2 = a + 2 * -↑k by ring,
        show b + 2 * (-↑k - 1) + 2 = b + 2 * -↑k by ring] at hh
    exact hh.symm.trans ih

abbrev transfer (η : CommonRadical w) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun p q => η.entry (p : ℕ) (2 + (q : ℕ))

lemma transfer_entry (η : CommonRadical w) (a b : ℤ) (h : b / 2 = a / 2 + 1) :
    η.entry a b = transfer η (phase a) (phase b) := by
  change η.entry a b = η.entry (phase a : ℕ) (2 + (phase b : ℕ))
  rw [← periodic_mul η (phase a : ℕ) (2 + (phase b : ℕ)) (a / 2)]
  congr 1 <;> linarith only [coord a, coord b, h]

noncomputable abbrev mat (η : CommonRadical w) (m : ℕ) : Matrix (idx m) (idx m) ℂ :=
  quotientMatrix η (2 * (m : ℤ)) 0
lemma entry_pow (η : CommonRadical w) (m : ℕ) :
    ∀ d : ℕ, 0 < d → ∀ a b : idx m,
      (((b : ℤ) / 2 - (a : ℤ) / 2 < d) → (mat η m ^ d) a b = 0) ∧
      (((b : ℤ) / 2 - (a : ℤ) / 2 = d) →
        (mat η m ^ d) a b = (transfer η ^ d) (phase a) (phase b)) := by
  classical
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hz : d = 0
    · subst d
      intro _ a b
      simp only [Nat.zero_add, pow_one, Nat.cast_one]
      exact ⟨fun h => supported η a b (by omega),
        fun h => transfer_entry η a b (by omega)⟩
    intro _ a b
    have ha := (idx_mem m a).mp a.property
    have hb := (idx_mem m b).mp b.property
    rw [pow_succ', Matrix.mul_apply]
    constructor
    · intro hab
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : (c : ℤ) / 2 ≤ (a : ℤ) / 2
      · exact mul_eq_zero_of_left (supported η a c hc) _
      · exact mul_eq_zero_of_right _ ((ih (by omega) c b).1 (by omega))
    · intro hab
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
      let k : ℤ := (a : ℤ) / 2 + 1
      have hk : 1 ≤ k ∧ k < (m : ℤ) := by dsimp [k]; omega
      let c₀ : idx m := ⟨2 * k, (idx_mem m _).2 (by omega)⟩
      let c₁ : idx m := ⟨2 * k + 1, (idx_mem m _).2 (by omega)⟩
      have hc₀ : (c₀ : ℤ) / 2 = k := by dsimp [c₀]; omega
      have hc₁ : (c₁ : ℤ) / 2 = k := by dsimp [c₁]; omega
      have hne : c₀ ≠ c₁ := by
        intro h
        have := congrArg Subtype.val h
        dsimp [c₀, c₁] at this
        omega
      let f := fun c : idx m => mat η m a c * (mat η m ^ d) c b
      change ∑ c, f c = _
      calc
        ∑ c, f c = ∑ c ∈ ({c₀, c₁} : Finset (idx m)), f c := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro c _ hc
          have hck : (c : ℤ) / 2 ≠ k := by
            intro he
            apply hc
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have hh : (c : ℤ) = 2 * k ∨ (c : ℤ) = 2 * k + 1 := by omega
            exact hh.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))
          by_cases h : (c : ℤ) / 2 ≤ (a : ℤ) / 2
          · exact mul_eq_zero_of_left (supported η a c h) _
          · exact mul_eq_zero_of_right _ ((ih (by omega) c b).1 (by dsimp [k] at hck; omega))
        _ = _ := by
          rw [Finset.sum_pair hne]
          dsimp [f]
          change η.entry a c₀ * (mat η m ^ d) c₀ b +
            η.entry a c₁ * (mat η m ^ d) c₁ b = _
          rw [transfer_entry η a c₀ (by dsimp [k] at hc₀; omega),
              transfer_entry η a c₁ (by dsimp [k] at hc₁; omega),
              (ih (by omega) c₀ b).2 (by dsimp [k] at hc₀; omega),
              (ih (by omega) c₁ b).2 (by dsimp [k] at hc₁; omega)]
          change _ = _
          simp only [c₀, c₁, phase_even, phase_odd]

lemma mat_pow_zero (η : CommonRadical w) (m : ℕ) (hm : 0 < m)
    (h : (transfer η ^ m) 1 1 = 0) : mat η m ^ m = 0 := by
  ext a b
  have ha := (idx_mem m a).mp a.property
  have hb := (idx_mem m b).mp b.property
  by_cases hh : (b : ℤ) / 2 - (a : ℤ) / 2 < (m : ℤ)
  · exact (entry_pow η m m hm a b).1 hh
  have he : (b : ℤ) / 2 - (a : ℤ) / 2 = (m : ℤ) := by omega
  have aa : (a : ℤ) = 2 * (0 : ℤ) + 1 := by omega
  have bb : (b : ℤ) = 2 * (m : ℤ) + 1 := by omega
  rw [(entry_pow η m m hm a b).2 he, aa, bb, phase_odd, phase_odd, h]
  rfl
def pre : ℕ → List ℤ
  | 0 => [1]
  | m + 1 => pre m ++ [2 * (m + 1 : ℤ), 2 * (m + 1 : ℤ) + 1]

lemma pre_mem (m : ℕ) (a : ℤ) : a ∈ pre m ↔ 1 ≤ a ∧ a ≤ 2 * (m : ℤ) + 1 := by
  induction m with
  | zero => simp [pre]; omega
  | succ m ih => simp [pre, ih]; omega

lemma pre_sorted (m : ℕ) : (pre m).Pairwise (· < ·) := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    rw [pre, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    have := (pre_mem _ _).mp ha
    simp at hb
    omega

lemma sorted_unique (a b : List ℤ) (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => have := (h y).2 (by simp); simp at this
  | cons x xs ih =>
    cases b with
    | nil => have := (h x).1 (by simp); simp at this
    | cons y ys =>
      have hx := (h x).1 (by simp)
      have hy := (h y).2 (by simp)
      simp only [List.mem_cons] at hx hy
      have hh : x = y := by
        rcases hx with hh | hh
        · exact hh
        rcases hy with he | he
        · exact he.symm
        exact (lt_asymm ((List.pairwise_cons.mp ha).1 _ he)
          ((List.pairwise_cons.mp hb).1 _ hh)).elim
      subst y
      congr 1
      apply ih _ (List.pairwise_cons.mp ha).2 (List.pairwise_cons.mp hb).2
      intro z
      by_cases hz : z = x
      · subst z
        exact iff_of_false (fun hz => (lt_irrefl _ ((List.pairwise_cons.mp ha).1 _ hz)))
          (fun hz => (lt_irrefl _ ((List.pairwise_cons.mp hb).1 _ hz)))
      · simpa only [List.mem_cons, hz, false_or] using h z

lemma sort_idx (m : ℕ) :
    (idx (m+1)).sort (· ≤ ·) = pre m ++ [2 * (m + 1 : ℤ) + 1] := by
  let l := pre m ++ [2 * (m + 1 : ℤ) + 1]
  have hs : l.Pairwise (· < ·) := by
    rw [show l = pre m ++ [2 * (m + 1 : ℤ) + 1] by rfl, List.pairwise_append]
    refine ⟨pre_sorted m, by simp, ?_⟩
    intro a ha b hb
    have := (pre_mem _ _).mp ha
    simp at hb
    omega
  have he : l.toFinset = idx (m+1) := by
    ext a
    simp [l, pre_mem, idx_mem]
    omega
  apply sorted_unique
  · have hh := Finset.pairwise_sort (idx (m+1)) (· ≤ ·)
    have hn := Finset.sort_nodup (idx (m+1)) (· ≤ ·)
    exact (hh.and hn).imp fun h => lt_of_le_of_ne h.1 h.2
  · exact hs
  · intro a
    rw [Finset.mem_sort, ← he, List.mem_toFinset]

lemma bump_append (x : ℤ) (r s : List ℤ) (h : ∀ a ∈ r, a < x) :
    bumpRow x (r ++ s) = (r ++ (bumpRow x s).1, (bumpRow x s).2) := by
  induction r with
  | nil => simp
  | cons a r ih =>
    have hh := h a (by simp)
    simp [bumpRow, show ¬ x < a by omega, ih (fun b hb => h b (by simp [hb]))]

lemma swap_even (k : ℤ) : swap (2 * k) = 2 * k + 1 := by
  unfold swap
  split <;> omega

lemma swap_odd (k : ℤ) : swap (2 * k + 1) = 2 * k := by
  unfold swap
  split <;> omega

lemma prefix_table (m : ℕ) :
    ∃ r rs, ((pre m).map swap).foldl rowInsert [] = r :: rs ∧
      r.length = m+1 ∧ ∀ a ∈ r, a ≤ 2 * (m : ℤ) := by
  induction m with
  | zero => exact ⟨[0], [], rfl, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨r, rs, hh, hl, hr⟩ := ih
    let x : ℤ := 2 * (m + 1 : ℤ)
    have h₁ := bump_append (x+1) r [] (fun a ha => by have := hr a ha; dsimp [x]; omega)
    have h₂ := bump_append x r [x+1] (fun a ha => by have := hr a ha; dsimp [x]; omega)
    simp [bumpRow] at h₁
    simp [bumpRow] at h₂
    refine ⟨r ++ [x], rowInsert rs (x+1), ?_, by simp [hl], ?_⟩
    · simp only [pre, List.map_append, List.foldl_append, hh, List.map_cons, List.map_nil,
        swap_even, swap_odd, List.foldl_cons, List.foldl_nil]
      change rowInsert (rowInsert (r :: rs) (x+1)) x = _
      simp only [rowInsert, h₁, h₂]
    · intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · have := hr a ha
        omega
      · simp [x]

lemma growth_pos (m : ℕ) (hm : 0 < m) :
    0 < ((growthPartition w (2 * (m : ℤ)) 0).map (fun row => row - m)).sum := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨r, rs, hh, hl, hr⟩ := prefix_table m
  let x : ℤ := 2 * (m + 1 : ℤ)
  have he := bump_append x r [] (fun a ha => by have := hr a ha; dsimp [x]; omega)
  simp [bumpRow] at he
  unfold growthPartition
  change 0 < ((((idx (m+1)).sort (· ≤ ·)).map swap).foldl rowInsert [] |>.map List.length |>.map
    (fun row => row - (m+1))).sum
  rw [sort_idx]
  simp only [List.map_append, List.foldl_append, hh, List.map_cons, List.map_nil,
    swap_odd, List.foldl_cons, List.foldl_nil]
  change 0 < (((rowInsert (r :: rs) x).map List.length).map _).sum
  simp [rowInsert, he, hl]
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

def replaceTransfer (η : CommonRadical w) (A : Two) : CommonRadical w where
  entry a b := if b / 2 = a / 2 + 1 then A (phase a) (phase b) else η.entry a b
  periodic a b := by
    have hh (t : ℤ) : phase (t + 2) = phase t := by
      unfold phase
      split <;> split <;> omega
    have hp := η.periodic a b
    change η.entry (a+2) (b+2) = η.entry a b at hp
    change (if (b + 2) / 2 = (a + 2) / 2 + 1 then
      A (phase (a+2)) (phase (b+2)) else η.entry (a+2) (b+2)) = _
    simp only [show (b+2)/2 = b/2+1 by omega, show (a+2)/2 = a/2+1 by omega,
      hh, hp, add_left_inj]
  supported a b h := by
    have hn : b / 2 ≠ a / 2 + 1 := by
      intro he
      apply h
      change a < b ∧ swap a < swap b
      unfold swap
      split <;> split <;> omega
    simp [hn, η.supported _ _ h]

lemma transfer_replace (η : CommonRadical w) (A : Two) :
    transfer (replaceTransfer η A) = A := by
  ext p q
  fin_cases p <;> fin_cases q <;> rfl

lemma replace_self (η : CommonRadical w) : replaceTransfer η (transfer η) = η := by
  cases η with
  | mk entry per supp =>
    unfold replaceTransfer
    congr 1
    funext a b
    change (if b/2 = a/2+1 then _ else _) = _
    split
    · symm
      exact transfer_entry ⟨entry, per, supp⟩ a b (by assumption)
    · rfl

abbrev line (η : CommonRadical w) (A B : Two) (x : ℂ) :=
  replaceTransfer η (A + x • B)

lemma finite_zeros (p : Polynomial ℂ) (hp : p ≠ 0) :
    {x : ℂ | p.eval x = 0}.Finite := by
  classical
  convert p.roots.toFinset.finite_toSet using 1
  ext x
  simp [Polynomial.mem_roots hp, Polynomial.IsRoot]

lemma line_open (η : CommonRadical w) (A B : Two) {U : Set (CommonRadical w)}
    (hU : @IsOpen _ (coefficientZariski w) U) (x : ℂ) (hx : line η A B x ∈ U) :
    {y : ℂ | line η A B y ∉ U}.Finite := by
  classical
  change TopologicalSpace.GenerateOpen _ U at hU
  induction hU with
  | basic s hs =>
    obtain ⟨p, rfl⟩ := hs
    let f : (ℤ × ℤ) → Polynomial ℂ := fun ab =>
      if ab.2 / 2 = ab.1 / 2 + 1 then
        Polynomial.C (A (phase ab.1) (phase ab.2)) +
          Polynomial.C (B (phase ab.1) (phase ab.2)) * Polynomial.X
      else Polynomial.C (η.entry ab.1 ab.2)
    let q := MvPolynomial.eval₂Hom Polynomial.C f p
    have he (y : ℂ) : q.eval y =
        MvPolynomial.eval (fun ab => (line η A B y).entry ab.1 ab.2) p := by
      have hf (ab : ℤ × ℤ) :
          (f ab).eval y = (line η A B y).entry ab.1 ab.2 := by
        by_cases h : ab.2 / 2 = ab.1 / 2 + 1
        · simp [f, replaceTransfer, h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
        · simp [f, replaceTransfer, h]
      change ((Polynomial.evalRingHom y).comp
        (MvPolynomial.eval₂Hom Polynomial.C f)) p = _
      rw [MvPolynomial.comp_eval₂Hom]
      apply DFunLike.congr_fun
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro ab
        simpa using hf ab
    have hn : q ≠ 0 := by
      intro h
      apply hx
      rw [← he, h, Polynomial.eval_zero]
    apply (finite_zeros q hn).subset
    intro y hy
    change q.eval y = 0
    rw [he]
    exact not_ne_iff.mp hy
  | univ => simp
  | inter s t hs ht ihs iht =>
    exact ((ihs hx.1).union (iht hx.2)).subset (by
      intro y hy
      exact not_and_or.mp hy)
  | sUnion S hS ih =>
    obtain ⟨s, hs, hxs⟩ := hx
    exact (ih s hs hxs).subset (fun y hy hy' => hy ⟨s, hs, hy'⟩)

def good (A : Two) : ℂ :=
  A 0 1 * A 1 0 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) *
    ((A 0 0 - A 1 1)^2 + 4 * A 0 1 * A 1 0)

def testMatrix : Two := !![0, 1; 1, 0]

lemma choose_good {U : Set (CommonRadical w)} (hU : @IsOpen _ (coefficientZariski w) U)
    (η : CommonRadical w) (hη : η ∈ U) : ∃ η' ∈ U, good (transfer η') ≠ 0 := by
  let A := transfer η
  let B := testMatrix - A
  have hx0 : line η A B 0 ∈ U := by
    change replaceTransfer η (A + (0:ℂ) • B) ∈ U
    rwa [zero_smul, add_zero, replace_self]
  have ht := line_open η A B hU 0 hx0
  let a := fun p q => Polynomial.C (A p q) + Polynomial.C (B p q) * Polynomial.X
  let p := a 0 1 * a 1 0 * (a 0 0 * a 1 1 - a 0 1 * a 1 0) *
    ((a 0 0 - a 1 1)^2 + 4 * a 0 1 * a 1 0)
  have he (x : ℂ) : p.eval x = good (A + x • B) := by
    simp [p, a, good, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring
  have hp : p ≠ 0 := by
    intro h
    have hh := he 1
    rw [h, Polynomial.eval_zero, one_smul, show A + B = testMatrix by dsimp [B]; abel] at hh
    norm_num [good, testMatrix, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
  obtain ⟨x, hx⟩ := (ht.union (finite_zeros p hp)).exists_notMem
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hx
  exact ⟨line η A B x, hx.1, by rw [transfer_replace, ← he]; exact hx.2⟩
lemma projectors (A : Two) (hA : good A ≠ 0) :
    ∃ (P Q : Two) (u v : ℂ), A = u • P + v • Q ∧
      P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧
      P 1 1 ≠ 0 ∧ Q 1 1 ≠ 0 ∧ v ≠ 0 := by
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  let D := (a-d)^2 + 4*b*c
  have hn : b * c * (a*d-b*c) * D ≠ 0 := hA
  have hbc : b*c ≠ 0 := fun h => hn (by rw [h]; simp)
  have hdet : a*d-b*c ≠ 0 := fun h => hn (by rw [h]; simp)
  have hD : D ≠ 0 := fun h => hn (by rw [h]; simp)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ ^ 2 = D := by
    exact IsAlgClosed.exists_pow_nat_eq D (by decide : 0 < 2)
  have hδn : δ ≠ 0 := fun h => hD (by rw [← hδ, h]; norm_num)
  let u := (a+d+δ)/2
  let v := (a+d-δ)/2
  have htrace : u+v=a+d := by dsimp [u,v]; ring
  have hprod : u*v=a*d-b*c := by
    dsimp [u,v]
    change δ ^ 2 = (a-d)^2 + 4*b*c at hδ
    linear_combination -hδ / 4
  have huv : u-v ≠ 0 := by
    rw [show u-v=δ by dsimp [u,v]; ring]
    exact hδn
  have hv : v ≠ 0 := fun h => hdet (by rw [← hprod,h,mul_zero])
  have hdv : d ≠ v := by
    intro h
    apply hbc
    linear_combination hprod - v*htrace + (a-v)*h
  have hdu : d ≠ u := by
    intro h
    apply hbc
    linear_combination hprod - u*htrace + (a-u)*h
  let N := A - v • (1 : Two)
  have hN : N * N = (u-v) • N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul] <;>
      change _ = _ 
    · change (a-v)*(a-v)+b*c = (u-v)*(a-v)
      linear_combination hprod - a*htrace
    · change (a-v)*b+b*(d-v) = (u-v)*b
      linear_combination -b*htrace
    · change c*(a-v)+(d-v)*c = (u-v)*c
      linear_combination -c*htrace
    · change c*b+(d-v)*(d-v) = (u-v)*(d-v)
      linear_combination hprod - d*htrace
  let P := (u-v)⁻¹ • N
  let Q : Two := 1-P
  have hPN : (u-v) • P = N := by simp [P, smul_smul, huv]
  have hPP : P * P = P := by
    dsimp [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, hN, smul_smul ((u-v)⁻¹) (u-v), inv_mul_cancel₀ huv, one_smul]
  have hPQ : P*Q = 0 := by simp [Q, mul_sub, hPP]
  have hQP : Q*P = 0 := by simp [Q, sub_mul, hPP]
  have hQQ : Q*Q = Q := by rw [show Q*Q = Q*1-Q*P by simp [Q, mul_sub], mul_one, hQP, sub_zero]
  have hdec : A = u • P + v • Q := by
    calc
      A = N + v • (1 : Two) := by simp [N]
      _ = (u-v) • P + v • (1 : Two) := by rw [hPN]
      _ = _ := by simp only [Q, sub_smul, smul_sub]; abel
  have hp11 : P 1 1 = (u-v)⁻¹ * (d-v) := by
    simp [P, N, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, d]
  have hq11 : Q 1 1 = (u-v)⁻¹ * (u-d) := by
    simp [Q, Matrix.sub_apply, hp11]
    field_simp [huv]
    ring
  exact ⟨P,Q,u,v,hdec,hPP,hQQ,hPQ,hQP,by simp [hp11, huv, sub_ne_zero.mpr hdv],
    by simp [hq11, huv, sub_ne_zero.mpr hdu.symm],hv⟩

lemma project_pow (P Q : Two) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (hPQ : P*Q=0) (hQP : Q*P=0) (x v : ℂ) (m : ℕ) (hm : 0 < m) :
    (x • P + v • Q)^m = x^m • P + v^m • Q := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      simp
    rw [pow_succ, ih (by omega), add_mul, mul_add, mul_add, pow_succ, pow_succ]
    simp [smul_smul, hPP, hQQ, hPQ, hQP, mul_comm x, mul_comm v]
lemma bad_parameter (P Q : Two) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (hPQ : P*Q=0) (hQP : Q*P=0) (hp : P 1 1 ≠ 0) (hq : Q 1 1 ≠ 0)
    (v : ℂ) (hv : v ≠ 0) (F : Set ℂ) (hF : F.Finite) :
    ∃ (x : ℂ) (m : ℕ), x ∉ F ∧ 0 < m ∧ ((x • P + v • Q)^m) 1 1 = 0 := by
  classical
  let m := hF.toFinset.card + 1
  have hm : 0 < m := by dsimp [m]; omega
  let z : ℂ := -(v^m * Q 1 1) / P 1 1
  have hz : z ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hv) hq)) hp
  let p : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C z
  have hd : p.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hpn : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hd
    omega
  have hpsep : p.Separable :=
    Polynomial.separable_X_pow_sub_C z (by exact_mod_cast (Nat.ne_of_gt hm)) hz
  have hc : p.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hpsep),
      IsAlgClosed.card_roots_eq_natDegree, hd]
  have hx : ∃ x ∈ p.roots.toFinset, x ∉ hF.toFinset := by
    by_contra! h
    have := Finset.card_le_card h
    rw [hc] at this
    dsimp [m] at this
    omega
  obtain ⟨x, hxr, hxf⟩ := hx
  have he := (Polynomial.mem_roots hpn).mp (Multiset.mem_toFinset.mp hxr)
  have he' : x^m = z := by
    apply sub_eq_zero.mp
    simpa [p, Polynomial.IsRoot] using he
  refine ⟨x, m, by simpa using hxf, hm, ?_⟩
  rw [project_pow P Q hPP hQQ hPQ hQP x v m hm]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, he']
  dsimp [z]
  field_simp [hp]
  <;> ring

end AffineCounterexample

open AffineCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_20383.main) := by
  classical
  intro h
  obtain ⟨U, ⟨η, hη⟩, hU, hgood⟩ := h 2 (by decide) AffineCounterexample.w
  obtain ⟨η', hη', hA⟩ := choose_good hU η hη
  obtain ⟨P,Q,u,v,hdec,hPP,hQQ,hPQ,hQP,hp,hq,hv⟩ := projectors _ hA
  have hu : line η' (v • Q) P u ∈ U := by
    change replaceTransfer η' (v • Q + u • P) ∈ U
    rwa [add_comm, ← hdec, replace_self]
  have hF := line_open η' (v • Q) P hU u hu
  obtain ⟨x,m,hx,hm,he⟩ := bad_parameter P Q hPP hQQ hPQ hQP hp hq v hv _ hF
  let ζ := line η' (v • Q) P x
  have hζ : ζ ∈ U := by simpa [ζ] using hx
  have hzero : mat ζ m ^ m = 0 := by
    apply mat_pow_zero ζ m hm
    change (transfer (replaceTransfer η' (v • Q + x • P)) ^ m) 1 1 = 0
    rw [transfer_replace, add_comm]
    exact he
  have hr := hgood ζ hζ (2 * (m:ℤ)) 0 m
  change (mat ζ m ^ m).rank = _ at hr
  rw [hzero, Matrix.rank_zero] at hr
  have := growth_pos m hm
  omega
