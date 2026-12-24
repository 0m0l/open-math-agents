import OMAStatements.S_finance_worst_subset_variance

-- Problem: Is a non-positively correlated portfolio always optimal for worst-subset variance?
-- Credit: @rongou
-- Koike, Lin and Wang, arXiv:2204.11438, Remark 4, Gaussian case.
--
-- Use diagonal matrices and individual graph edges as generators. Separation
-- gives a distribution on subsets with singleton and pair inequalities.
-- Copying the side of one vertex onto another makes the pair inequalities
-- tight at an extremum. Orient each cut away from a reference vertex.
-- For a suitable reference the expected subset variance is at least the
-- dual objective for every prescribed covariance matrix. This rules out
-- strict separation, so a mixture of the generators attains the infimum.

open OMA.S_finance_worst_subset_variance Finset Matrix
noncomputable section
namespace SubsetOpt
variable {n : ℕ}

section

abbrev I (n : ℕ) := Fin n
abbrev K (n : ℕ) := Finset (I n)
abbrev Y (n : ℕ) := I n → ℝ
abbrev Weights (n : ℕ) := K n → ℝ
abbrev Cov (n : ℕ) := Matrix (I n) (I n) ℝ
abbrev Pair (n : ℕ) := Y n × Weights n

def bit (i : I n) (s : K n) : ℝ := if i ∈ s then 1 else 0
def sep (i j : I n) (s : K n) : ℝ := (bit i s - bit j s)^2
def avg (b f : Weights n) := ∑ s, b s * f s
def prob (b : Weights n) (i : I n) := avg b (bit i)
def gap (b : Weights n) (i j : I n) := avg b (sep i j)
def score (d y : Y n) := ∑ i, d i * y i
def row (b : Weights n) (i : I n) := ∑ j, gap b i j
def total (b : Weights n) := ∑ i, row b i

structure Feas (y : Y n) (b : Weights n) : Prop where
  nn : ∀ s, 0 ≤ b s
  one : ∑ s, b s = 1
  diag : ∀ i, y i ≤ prob b i
  edge : ∀ i j, i ≠ j → y i + y j ≤ gap b i j

variable {y : Y n} {b : Weights n}

theorem gap_symm (b : Weights n) (i j : I n) : gap b i j = gap b j i := by
  unfold gap avg sep
  apply sum_congr rfl
  intro s _
  rw [sub_sq_comm]

@[simp] theorem gap_self (b : Weights n) (i : I n) : gap b i i = 0 := by
  simp [gap, avg, sep]

theorem Feas.le_one (h : Feas y b) (i : I n) : y i ≤ 1 := by
  apply (h.diag i).trans
  unfold prob avg
  rw [← h.one]
  apply sum_le_sum
  intro s _
  unfold bit
  split <;> simp [h.nn]

theorem triangle (h : Feas y b) (i j k : I n) :
    gap b j k ≤ gap b i j + gap b i k := by
  unfold gap avg
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.nn _)
  unfold sep bit
  split_ifs <;> norm_num

def move (r : I n → I n) (s : K n) : K n := univ.filter (fun k => r k ∈ s)
def moved (b : Weights n) (r : I n → I n) (u : K n) : ℝ :=
  ∑ s, if move r s = u then b s else 0

theorem avg_moved (b f : Weights n) (r : I n → I n) :
    avg (moved b r) f = avg b (fun s => f (move r s)) := by
  simp only [avg, moved, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem prob_moved (b : Weights n) (r : I n → I n) (i : I n) :
    prob (moved b r) i = prob b (r i) := by
  simp [prob, avg_moved, bit, move]
  rfl

theorem gap_moved (b : Weights n) (r : I n → I n) (i j : I n) :
    gap (moved b r) i j = gap b (r i) (r j) := by
  simp [gap, avg_moved, sep, bit, move]
  rfl

def blend {α : Type} (t : ℝ) (b c : α → ℝ) (i : α) :=
  (1-t)*b i + t*c i

theorem sum_blend {α : Type} [Fintype α] (t : ℝ) (b c : α → ℝ) :
    ∑ i, blend t b c i = (1-t)*(∑ i, b i) + t*(∑ i, c i) := by
  simp [blend, sum_add_distrib, mul_sum]

theorem avg_blend (t : ℝ) (b c f : Weights n) :
    avg (blend t b c) f = (1-t)*avg b f + t*avg c f := by
  simp [avg, blend, add_mul, mul_sum, sum_add_distrib, mul_assoc]

theorem gap_blend (t : ℝ) (b c : Weights n) (i j : I n) :
    gap (blend t b c) i j = (1-t)*gap b i j + t*gap c i j :=
  avg_blend t b c _

theorem total_blend (t : ℝ) (b c : Weights n) :
    total (blend t b c) = (1-t)*total b + t*total c := by
  simp only [total, row, gap_blend, sum_add_distrib, mul_sum]

end

section

def region (l : Y n) := {p : Pair n | l ≤ p.1 ∧ Feas p.1 p.2}

theorem region_compact (l : Y n) : IsCompact (region l) := by
  have he : region l =
      {p : Pair n | l ≤ p.1} ∩
      {p | 0 ≤ p.2} ∩
      {p | (∑ s, p.2 s) = 1} ∩
      (⋂ i, {p | p.1 i ≤ prob p.2 i}) ∩
      (⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {p | p.1 i + p.1 j ≤ gap p.2 i j}) := by
    ext p
    simp only [region, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ⟨hl, h⟩ => ⟨⟨⟨⟨hl, h.nn⟩, h.one⟩, h.diag⟩, h.edge⟩,
      fun ⟨⟨⟨⟨hl, h1⟩, h2⟩, h3⟩, h4⟩ => ⟨hl, h1, h2, h3, h4⟩⟩
  apply (isCompact_Icc (a := (l, (0 : Weights n))) (b := ((1 : Y n), (1 : Weights n)))).of_isClosed_subset
  · rw [he]
    refine ((((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_const continuous_snd)).inter
        (isClosed_eq ?_ continuous_const)).inter ?_).inter ?_
    · fun_prop
    · apply isClosed_iInter
      intro i
      unfold prob avg
      exact isClosed_le (by fun_prop) (by fun_prop)
    · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      unfold gap avg
      exact isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨y,b⟩ ⟨hl,h⟩
    refine ⟨⟨hl, h.nn⟩, ⟨h.le_one, ?_⟩⟩
    intro s
    exact (single_le_sum (f := b) (fun k _ => h.nn k) (mem_univ s)).trans h.one.le

structure Best (d y : Y n) (b : Weights n) : Prop extends Feas y b where
  improve : ∀ (z : Y n) (c : Weights n), y ≤ z → Feas z c → score d z ≤ score d y
  least : ∀ (c : Weights n), Feas y c → total b ≤ total c

theorem continuous_total : Continuous (fun p : Pair n => total p.2) := by
  unfold total row gap avg
  fun_prop

theorem choose_best (d l : Y n) (a : Weights n) (h : Feas l a) :
    ∃ y b, l ≤ y ∧ Best d y b := by
  let f : Pair n → ℝ := fun p => score d p.1
  let g : Pair n → ℝ := fun p => total p.2
  have cf : Continuous f := by unfold f score; fun_prop
  have cg : Continuous g := continuous_total
  have cp := region_compact l
  obtain ⟨p,hp,hmax⟩ := cp.exists_isMaxOn ⟨(l,a), le_rfl,h⟩ cf.continuousOn
  obtain ⟨q,⟨hq,hf⟩,hmin⟩ := (cp.inter_right (isClosed_eq cf (continuous_const (y := f p)))).exists_isMinOn
    ⟨p,hp,rfl⟩ cg.continuousOn
  change f q = f p at hf
  refine ⟨q.1,q.2,hq.1,hq.2,?_,?_⟩
  · intro z c hz hc
    exact (show f (z,c) ≤ f p from hmax (show (z,c) ∈ region l from
      ⟨le_trans hq.1 hz, hc⟩)).trans hf.ge
  · intro c hc
    change g q ≤ g (q.1,c)
    exact hmin (show (q.1,c) ∈ region l ∩ {x | f x = f p} from ⟨⟨hq.1,hc⟩,hf⟩)

end

section

def copyTo (i j k : I n) : I n := if k = i then j else k

theorem sum_copy (f : Y n) (i j : I n) :
    (∑ k, f (copyTo i j k)) = (∑ k, f k) + (f j - f i) := by
  have he : ∀ k, f (copyTo i j k) = f k + (if i = k then f j - f i else 0) := by
    intro k
    by_cases h : k=i
    · subst k; simp [copyTo]
    · simp [copyTo, h, Ne.symm h]
  simp_rw [he, sum_add_distrib]
  simp

theorem total_copy (b : Weights n) (i j : I n) :
    total (moved b (copyTo i j)) =
      total b + 2*(row b j - row b i - gap b i j) := by
  have h (k : I n) : row (moved b (copyTo i j)) k =
      row b (copyTo i j k) + (gap b j (copyTo i j k) - gap b i (copyTo i j k)) := by
    unfold row
    simp only [gap_moved]
    rw [sum_copy (gap b (copyTo i j k)) i j,
      gap_symm b j (copyTo i j k), gap_symm b i (copyTo i j k)]
  unfold total
  simp_rw [h, sum_add_distrib, sum_sub_distrib]
  rw [sum_copy (row b), sum_copy (gap b j), sum_copy (gap b i), gap_self, gap_self, gap_symm b j i]
  unfold row
  ring

theorem blend_score (d y : Y n) (i j : I n) (t : ℝ) :
    score d (blend t y (y ∘ copyTo i j)) = score d y + t*d i*(y j-y i) := by
  have he (k : I n) : d k * blend t y (y ∘ copyTo i j) k =
      d k*y k + if i=k then t*d i*(y j-y i) else 0 := by
    by_cases e : k=i
    · subst k
      simp only [blend, Function.comp_apply, copyTo, if_true]; ring
    · simp only [blend, Function.comp_apply, copyTo, if_neg e, if_neg (Ne.symm e), add_zero]; ring
  simp [score, he, sum_add_distrib]

theorem blend_mono (y : Y n) {i j : I n} (hy : y i ≤ y j) {t : ℝ} (ht : 0 ≤ t) :
    y ≤ blend t y (y ∘ copyTo i j) := by
  intro k
  simp only [blend, Function.comp_apply, copyTo]
  split
  · next e => subst k; nlinarith
  · exact le_of_eq (by ring)

theorem blend_feas {y : Y n} {b : Weights n} (h : Feas y b)
    {i j : I n} (ne : i ≠ j) (slack : y i+y j < gap b i j) :
    ∃ t : ℝ, 0 < t ∧ Feas (blend t y (y ∘ copyTo i j)) (blend t b (moved b (copyTo i j))) := by
  let r := copyTo i j
  let g := gap b i j - y i - y j
  have pos : 0 < g := by unfold g; linarith
  let t := g/(g+2)
  have ht : 0 < t := by unfold t; positivity
  have hsub : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one (by positivity : 0 < g+2)).mpr (by linarith))
  have rel : t*(g+2)=g := div_mul_cancel₀ g (by positivity)
  have good : (1-t)*(y i + y j) + t*(y j+y j) ≤ (1-t)*gap b i j := by
    have hj := h.le_one j
    unfold g at rel
    nlinarith [mul_le_mul_of_nonneg_left hj ht.le]
  refine ⟨t,ht,?_,?_,?_,?_⟩
  · intro s
    apply add_nonneg (mul_nonneg hsub (h.nn _))
    exact mul_nonneg ht.le (sum_nonneg fun u _ => by split <;> simp [h.nn])
  · have hm := avg_moved b (fun _ => 1) r
    simp only [avg, mul_one, h.one] at hm
    rw [sum_blend, h.one, hm]; ring
  · intro k
    change (1-t)* y k + t*y (r k) ≤ avg (blend t b (moved b r)) _
    rw [avg_blend]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.diag _) hsub)
      (mul_le_mul_of_nonneg_left (show y (r k) ≤ prob (moved b r) k by
        rw [prob_moved]; exact h.diag _) ht.le)
  · intro k l kl
    rw [gap_blend, gap_moved]
    have he (u v : I n) : blend t y (y ∘ r) u + blend t y (y ∘ r) v =
        (1-t)*(y u+y v)+t*(y (r u)+y (r v)) := by simp only [blend, Function.comp_apply];ring
    rw [he]
    by_cases e : r k = r l
    · have cases' : (k=i ∧ l=j) ∨ (k=j ∧ l=i) := by
        unfold r copyTo at e
        split_ifs at e <;> grind
      rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simpa [r, copyTo, Ne.symm ne] using good
      · simpa [r, copyTo, Ne.symm ne, gap_symm b k l, add_comm (y k) (y l)] using good
    · exact add_le_add (mul_le_mul_of_nonneg_left (h.edge k l kl) hsub)
        (mul_le_mul_of_nonneg_left (h.edge _ _ e) ht.le)

end

section

variable {d y : Y n} {b : Weights n} {i j : I n}

theorem unequal (h : Best d y b) (hd : ∀ i, 0 < d i) (lt : y i < y j) :
    gap b i j = y i + y j := by
  have ne : i ≠ j := fun e => lt.ne (congrArg y e)
  refine le_antisymm ?_ (h.edge i j ne)
  by_contra! slack
  obtain ⟨t, ht, ok⟩ := blend_feas h.toFeas ne slack
  have e := h.improve _ _ (blend_mono y lt.le ht.le) ok
  rw [blend_score] at e
  exact (lt_add_of_pos_right _ (mul_pos (mul_pos ht (hd i)) (sub_pos.mpr lt))).not_ge e

theorem same_row (h : Best d y b) (ne : i ≠ j) (eq : y i = y j)
    (ge : row b j ≤ row b i) (pos : 0 ≤ y i) : gap b i j = y i + y j := by
  refine le_antisymm ?_ (h.edge i j ne)
  by_contra! slack
  obtain ⟨t, ht, ok⟩ := blend_feas h.toFeas ne slack
  have fixed : blend t y (y ∘ copyTo i j) = y := by
    funext k
    simp only [blend, Function.comp_apply, copyTo]
    split
    · next e => rw [e, eq]; ring
    · ring
  rw [fixed] at ok
  have e := h.least _ ok
  rw [total_blend, total_copy] at e
  have neg : 0 < gap b i j + row b i - row b j := by linarith
  nlinarith [mul_pos ht neg]

theorem tight (h : Best d y b) (hd : ∀ i, 0 < d i) (nn : ∀ i, 0 ≤ y i)
    (i j : I n) (ne : i ≠ j) : gap b i j = y i + y j := by
  rcases lt_trichotomy (y i) (y j) with lt|eq|gt
  · exact unequal h hd lt
  · rcases le_total (row b j) (row b i) with r|r
    · exact same_row h ne eq r (nn i)
    · rw [gap_symm, same_row h (Ne.symm ne) eq.symm r (nn j), add_comm]
  · rw [gap_symm, unequal h hd gt, add_comm]

theorem singleton_bound (h : Best d y b) (hd : ∀ i, 0 < d i) (hi : y i < 0) :
    ∃ j, score d y ≤ d j := by
  by_cases ex : ∃ j, 0 < y j
  · obtain ⟨j,hj⟩ := ex
    have nonpos (k : I n) (ne : k ≠ j) : y k ≤ 0 := by
      by_contra! hk
      have z := triangle h.toFeas i k j
      rw [unequal h hd (hi.trans hk), unequal h hd (hi.trans hj)] at z
      linarith [h.edge k j ne]
    refine ⟨j, ?_⟩
    calc
      score d y ≤ ∑ k, if k=j then d j else 0 := by
        apply sum_le_sum
        intro k _
        by_cases e : k=j
        · subst k
          rw [if_pos rfl]
          exact mul_le_of_le_one_right (hd j).le (h.toFeas.le_one j)
        · rw [if_neg e]
          exact mul_nonpos_of_nonneg_of_nonpos (hd k).le (nonpos k e)
      _ = d j := by simp
  · push Not at ex
    exact ⟨i, le_trans (sum_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos
      (hd k).le (ex k))) (hd i).le⟩

end

section

def variance (M : Cov n) (s : K n) := ∑ i ∈ s, ∑ j ∈ s, M i j

theorem var_le (M : Cov n) (s : K n) : variance M s ≤ worstSubsetVariance M :=
  le_sup' (variance M) (mem_univ s)

def opposite (k : I n) (s : K n) := univ.filter (fun i => sep i k s = 1)

theorem one_or_zero (i k : I n) (s : K n) : sep i k s = 0 ∨ sep i k s = 1 := by
  unfold sep bit; split_ifs <;> norm_num

theorem var_opposite (M : Cov n) (k : I n) (s : K n) :
    variance M (opposite k s) = ∑ i, ∑ j, M i j * (sep i k s * sep j k s) := by
  unfold variance opposite
  simp only [sum_filter]
  apply sum_congr rfl
  intro i _
  rcases one_or_zero i k s with h|h
  · simp [h]
  · simp only [h, if_true, one_mul]
    apply sum_congr rfl
    intro j _
    rcases one_or_zero j k s with h'|h' <;> simp [h']

theorem polarization (b : Weights n) (i j k : I n) :
    avg b (fun s => sep i k s * sep j k s) =
      (gap b i k + gap b j k - gap b i j)/2 := by
  unfold gap avg
  rw [← sum_add_distrib, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro s _
  simp only [sep, bit]
  split_ifs <;> ring

def correction (i j k : I n) : ℝ :=
  1 - (if i=k then 1 else 0) - (if j=k then 1 else 0)

theorem moments {b : Weights n} {y : Y n}
    (eq : ∀ i j, i ≠ j → gap b i j = y i + y j) (i j k : I n) :
    avg b (fun s => sep i k s * sep j k s) =
      (if i=j then y i else 0) + y k * correction i j k := by
  rw [polarization]
  unfold correction
  by_cases h : i = j
  · subst j
    by_cases e : i = k
    · subst k; simp
    · rw [eq i k e, gap_self, if_pos rfl, if_neg e]; ring
  · rw [eq i j h, if_neg h]
    by_cases e : i = k
    · subst k
      rw [gap_self, eq j i (Ne.symm h), if_pos rfl, if_neg (Ne.symm h)]
      ring
    by_cases f : j = k
    · subst k
      rw [gap_self, eq i j h, if_neg h, if_pos rfl]; ring
    rw [eq i k e, eq j k f, if_neg e, if_neg f]; ring

def remain (M : Cov n) (k : I n) :=
  ∑ i, ∑ j, M i j * correction i j k

theorem good_ref (hn : 4 ≤ n) {M : Cov n} (ps : M.PosSemidef) :
    ∃ k, 0 ≤ remain M k := by
  have pos : 0 ≤ ∑ i, ∑ j, M i j := by
    simpa [dotProduct, mulVec, star_trivial] using ps.dotProduct_mulVec_nonneg (fun _ => (1:ℝ))
  have coeff (i j : I n) : (∑ k, correction i j k) = (n:ℝ) - 2 := by
    simp [correction, sum_sub_distrib, I]
    ring
  have tot : (∑ k, remain M k) = (∑ i, ∑ j, M i j) * ((n:ℝ)-2) := by
    unfold remain
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, coeff]
  by_contra! bad
  have : Nonempty (I n) := ⟨⟨0, by omega⟩⟩
  have neg := sum_neg (s := univ) (fun k _ => bad k) univ_nonempty
  rw [tot] at neg
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact neg.not_ge (mul_nonneg pos (by linarith))

end

section

variable {d y : Y n} {b : Weights n}

theorem expected (M : Cov n) (hm : ∀ i, M i i = d i)
    (eq : ∀ i j, i ≠ j → gap b i j = y i + y j) (k : I n) :
    avg b (fun s => variance M (opposite k s)) = score d y + y k * remain M k := by
  calc
    _ = ∑ i, ∑ j, M i j * avg b (fun s => sep i k s * sep j k s) := by
      simp only [avg, var_opposite, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by
      simp_rw [moments eq, mul_add, sum_add_distrib]
      congr 1
      · simp [mul_ite, score, hm]
      · unfold remain
        simp only [mul_sum]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring

theorem average_le (h : Feas y b) (M : Cov n) (k : I n) :
    avg b (fun s => variance M (opposite k s)) ≤ worstSubsetVariance M := by
  calc
    _ ≤ ∑ s, b s * worstSubsetVariance M :=
      sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (var_le M _) (h.nn s))
    _ = _ := by rw [← sum_mul, h.one, one_mul]

theorem dual_bound (hn : 4 ≤ n) (hd : ∀ i, 0 < d i)
    (h : Feas y b) (M : Cov n) (ps : M.PosSemidef) (hm : ∀ i, M i i = d i) :
    score d y ≤ worstSubsetVariance M := by
  obtain ⟨z,c,le,best⟩ := choose_best d y b h
  have inc : score d y ≤ score d z :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hd i).le
  apply inc.trans
  by_cases nn : ∀ i, 0 ≤ z i
  · obtain ⟨k,hk⟩ := good_ref hn ps
    have e := average_le best.toFeas M k
    rw [expected M hm (tight best hd nn)] at e
    exact (le_add_of_nonneg_right (mul_nonneg (nn k) hk)).trans e
  · push Not at nn
    obtain ⟨i,hi⟩ := nn
    obtain ⟨j,hj⟩ := singleton_bound best hd hi
    exact hj.trans (by simpa [variance, hm] using var_le M {j})

end

section

def unitVec (i : I n) : Y n := Pi.single i 1

def singlePt (D : ℝ) (i : I n) : Pair n := D • (unitVec i, bit i)
def doublePt (D : ℝ) (i j : I n) : Pair n := (D/2) • (unitVec i + unitVec j, sep i j)
def atoms (n : ℕ) (D : ℝ) : Set (Pair n) :=
  Set.range (singlePt (n := n) D) ∪
  Set.range (fun p : {p : I n × I n // p.1 ≠ p.2} => doublePt D p.val.1 p.val.2)

def realize (p : Pair n) : Prop :=
  ∃ S : Cov n, S.PosSemidef ∧ (∀ i j, i ≠ j → S i j ≤ 0) ∧
    (∀ i, S i i = p.1 i) ∧ ∀ s, variance S s = p.2 s

theorem mixing {p q : Pair n} (hp : realize p) (hq : realize q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : realize (a • p + b • q) := by
  obtain ⟨S,hS,offS,dS,vS⟩ := hp
  obtain ⟨T,hT,offT,dT,vT⟩ := hq
  refine ⟨a • S + b • T, (hS.smul ha).add (hT.smul hb), ?_, ?_, ?_⟩
  · intro i j ne
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (offS i j ne))
      (mul_nonpos_of_nonneg_of_nonpos hb (offT i j ne))
  · intro i
    change a * S i i + b * T i i = a * p.1 i + b * q.1 i
    rw [dS, dT]
  · intro s
    change variance _ _ = a * p.2 s + b * q.2 s
    rw [← vS, ← vT]
    simp only [variance, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]

theorem gram (c : ℝ) (hc : 0 ≤ c) (v : Y n) (f : Y n) (g : Weights n)
    (off : ∀ i j, i ≠ j → v i * v j ≤ 0) (diag : ∀ i, v i ^ 2 = f i)
    (value : ∀ s : K n, (∑ i ∈ s, v i)^2 = g s) : realize (c • (f,g)) := by
  have ps : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  refine ⟨c • vecMulVec v v, ps.smul hc, ?_, ?_, ?_⟩
  · exact fun i j ne => mul_nonpos_of_nonneg_of_nonpos hc (off i j ne)
  · intro i
    change c*(v i*v i) = c*f i
    rw [← sq, diag]
  · intro s
    change variance _ _ = c * g s
    rw [← value, sq]
    simp only [variance, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, mul_sum, sum_mul]
    rw [sum_comm]

theorem unit_sum (i : I n) (s : K n) : ∑ a ∈ s, unitVec i a = bit i s := by
  simp [unitVec, Pi.single_apply, bit]

theorem single_real {D : ℝ} (hd : 0 ≤ D) (i : I n) : realize (singlePt D i) := by
  apply gram D hd (unitVec i)
  · intro a b ne
    simp only [unitVec, Pi.single_apply]
    split_ifs <;> norm_num; grind
  · intro a
    simp only [unitVec, Pi.single_apply]
    split <;> norm_num
  · intro s
    rw [unit_sum]
    unfold bit
    split <;> norm_num

theorem double_real {D : ℝ} (hd : 0 ≤ D) (i j : I n) (h : i ≠ j) :
    realize (doublePt D i j) := by
  apply gram (D/2) (by positivity) (unitVec i - unitVec j)
  · intro a b ne
    simp only [Pi.sub_apply, unitVec, Pi.single_apply]
    split_ifs <;> norm_num <;> grind
  · intro a
    simp only [Pi.sub_apply, Pi.add_apply, unitVec, Pi.single_apply]
    split_ifs <;> norm_num; grind
  · intro s
    simp only [sep, Pi.sub_apply, sum_sub_distrib, unit_sum]

theorem realize_hull {D : ℝ} (hd : 0 ≤ D) {p : Pair n}
    (hp : p ∈ convexHull ℝ (atoms n D)) : realize p := by
  apply convexHull_min (s := atoms n D) (t := {q | realize q}) (𝕜 := ℝ) _ _ hp
  · rintro _ (⟨i,rfl⟩|⟨⟨⟨i,j⟩,ne⟩,rfl⟩)
    · exact single_real hd i
    · exact double_real hd i j ne
  · intro a ha b hb u v hu hv _
    exact mixing ha hb hu hv

end

section

def box (d : Y n) (L : ℝ) := {p : Pair n | p.1 = d ∧ ∀ s, p.2 s ≤ L}

theorem box_regular (d : Y n) (L : ℝ) : Convex ℝ (box d L) ∧ IsClosed (box d L) := by
  constructor
  · intro p hp q hq a b ha hb hab
    refine ⟨?_,?_⟩
    · change a • p.1 + b • q.1 = d
      rw [hp.1, hq.1, ← add_smul, hab, one_smul]
    · intro s
      change a * p.2 s + b * q.2 s ≤ L
      calc
        _ ≤ a*L + b*L := add_le_add (mul_le_mul_of_nonneg_left (hp.2 s) ha)
          (mul_le_mul_of_nonneg_left (hq.2 s) hb)
        _ = L := by rw [← add_mul, hab, one_mul]
  · have e : box d L = {p : Pair n | p.1 = d} ∩ ⋂ s, {p | p.2 s ≤ L} := by
      ext p; simp [box]
    rw [e]
    exact (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_iInter (fun _ => isClosed_le (by fun_prop) continuous_const))

abbrev Test (n : ℕ) := Pair n →L[ℝ] ℝ
def price (f : Test n) (i : I n) := f (unitVec i,0)
def wt (f : Test n) (s : K n) := f (0, Pi.single s 1)

theorem expand (f : Test n) (u : Y n) (v : Weights n) :
    f (u,v) = score u (price f) + avg (wt f) v := by
  have e : (u,v) =
      (∑ i, u i • (unitVec i, (0 : Weights n))) +
      (∑ s, v s • ((0 : Y n), (Pi.single s 1 : Weights n))) := by
    ext k
    · simp [Prod.fst_sum, Finset.sum_apply, unitVec, Pi.single_apply, mul_ite]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
  rw [e, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, price, wt, score, avg]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable {d : Y n} {L u : ℝ} {f : Test n}

theorem weight_nonneg (bound : ∀ p ∈ box d L, f p < u) (s : K n) :
    0 ≤ wt f s := by
  let P : Pair n := (d, fun _ => L)
  let e : Pair n := (0, Pi.single s 1)
  have hP := bound P ⟨rfl,fun _ => le_rfl⟩
  change 0 ≤ f e
  by_contra! neg
  let t := (u-f P) / (-f e)
  have ht : 0 < t := div_pos (sub_pos.mpr hP) (neg_pos.mpr neg)
  have he : P - t • e ∈ box d L := by
    refine ⟨by simp [P,e], fun a => ?_⟩
    change L - t * ((Pi.single s 1 : Weights n) a) ≤ L
    rw [Pi.single_apply]
    split <;> simp [ht.le]
  have z := bound _ he
  rw [map_sub, map_smul, smul_eq_mul] at z
  have h : t * (-f e) = u - f P := div_mul_cancel₀ _ (by linarith)
  linarith

theorem separate {D : ℝ}
    (dis : Disjoint (box d L) (convexHull ℝ (atoms n D))) :
    ∃ (f : Test n) (u : ℝ), (∀ p ∈ box d L, f p < u) ∧
      (∀ i, u < f (singlePt D i)) ∧ ∀ i j, i ≠ j → u < f (doublePt D i j) := by
  have fin : (atoms n D).Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨hc,cl⟩ := box_regular d L
  obtain ⟨f,u,v,h,lt,hv⟩ := geometric_hahn_banach_closed_compact hc cl
    (convex_convexHull ℝ _) (fin.isCompact_convexHull ℝ) dis
  refine ⟨f,u,h,fun i => lt.trans (hv _ (subset_convexHull ℝ _ ?_)),
    fun i j ne => lt.trans (hv _ (subset_convexHull ℝ _ ?_))⟩
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨⟨(i,j),ne⟩,rfl⟩

end

section

theorem charge (f : Test n) (i : I n) (v : Weights n) :
    f (unitVec i, v) = price f i + avg (wt f) v := by
  rw [expand]
  simp [score, unitVec, Pi.single_apply, ite_mul]

theorem price_edge (f : Test n) (i j : I n) (v : Weights n) :
    f (unitVec i + unitVec j, v) = price f i + price f j + avg (wt f) v := by
  rw [expand]
  simp [score, Pi.add_apply, add_mul, sum_add_distrib, unitVec, Pi.single_apply, ite_mul]

theorem normalize {b : Weights n} {z d : Y n} {L : ℝ}
    (hd : ∀ i, 0 < d i) (nn : ∀ s, 0 ≤ b s)
    (single : ∀ i, z i ≤ prob b i)
    (two : ∀ i j, i ≠ j → z i + z j ≤ gap b i j)
    (gain : L * (∑ s, b s) < score d z) :
    ∃ (y : Y n) (c : Weights n), Feas y c ∧ L < score d y := by
  let B := ∑ s, b s
  have hB : 0 < B := by
    by_contra! h
    have zero : b = 0 := by
      ext s
      exact le_antisymm ((single_le_sum (f := b) (fun x _ => nn x) (mem_univ s)).trans h) (nn s)
    subst b
    simp [score] at gain
    exact gain.not_ge (sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos
      (hd i).le (by simpa [prob, avg] using single i)))
  refine ⟨fun i => z i/B, fun s => b s/B, ⟨fun s => div_nonneg (nn s) hB.le, ?_, ?_, ?_⟩, ?_⟩
  · rw [← sum_div]; exact div_self hB.ne'
  · intro i
    simpa only [prob, avg, sum_div, div_mul_eq_mul_div] using
      div_le_div_of_nonneg_right (single i) hB.le
  · intro i j ne
    rw [← add_div]
    simpa only [gap, avg, sum_div, div_mul_eq_mul_div] using
      div_le_div_of_nonneg_right (two i j ne) hB.le
  · simpa only [score, sum_div, mul_div_assoc] using (lt_div_iff₀ hB).mpr gain

theorem alternative {d : Y n} {L : ℝ}
    (hd : ∀ i, 0 < d i) (pos : 0 < ∑ i, d i)
    (dis : Disjoint (box d L) (convexHull ℝ (atoms n (∑ i, d i)))) :
    ∃ (y : Y n) (c : Weights n), Feas y c ∧ L < score d y := by
  let D := ∑ i, d i
  obtain ⟨f,u,bound,hs,he⟩ := separate dis
  let z := fun i => u/D - price f i
  apply normalize (z := z) hd (weight_nonneg bound)
  · intro i
    have h : u < f (singlePt D i) := hs i
    rw [singlePt, map_smul, smul_eq_mul, charge] at h
    change u / D - price f i ≤ avg (wt f) (bit i)
    rw [sub_le_iff_le_add, div_le_iff₀ pos]
    nlinarith
  · intro i j ne
    have h : u < f (doublePt D i j) := he i j ne
    rw [doublePt, map_smul, smul_eq_mul, price_edge] at h
    change u/D - price f i + (u/D - price f j) ≤ avg (wt f) (sep i j)
    have q : u/D * D = u := div_mul_cancel₀ _ pos.ne'
    apply le_of_mul_le_mul_right _ pos
    nlinarith
  · have h := bound (d,fun _ => L) ⟨rfl, fun _ => le_rfl⟩
    rw [expand] at h
    simp only [avg, ← sum_mul, score] at h
    change L * (∑ s, wt f s) < ∑ i, d i * (u/D - price f i)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    have q : (∑ i, d i) * (u/D) = u := mul_div_cancel₀ _ pos.ne'
    linarith

end

section

theorem optimal (hn : 4 ≤ n) (σ : I n → ℝ) (hs : ∀ i, 0 < σ i) :
    ∃ S ∈ admissible σ, (∀ i j, i ≠ j → S i j ≤ 0) ∧
      ∀ T ∈ admissible σ, worstSubsetVariance S ≤ worstSubsetVariance T := by
  let d := fun i => σ i ^ 2
  have hd (i : I n) : 0 < d i := pow_pos (hs i) 2
  have active : (univ : Finset (I n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have pos : 0 < ∑ i, d i := sum_pos (fun i _ => hd i) active
  let vals := worstSubsetVariance '' (admissible σ)
  have inhabited : vals.Nonempty := by
    have ok : diagonal d ∈ admissible σ :=
      ⟨PosSemidef.diagonal (fun i => (hd i).le), by intro i; simp [d]⟩
    exact ⟨_, ⟨_,ok,rfl⟩⟩
  have below : BddBelow vals := by
    refine ⟨0, ?_⟩
    rintro _ ⟨M, _, rfl⟩
    simpa [variance] using var_le M ∅
  have touch : ¬ Disjoint (box d (sInf vals)) (convexHull ℝ (atoms n (∑ i, d i))) := by
    intro dis
    obtain ⟨y,b,h,gt⟩ := alternative hd pos dis
    apply gt.not_ge
    apply le_csInf inhabited
    rintro _ ⟨M, ok, rfl⟩
    exact dual_bound hn hd h M ok.1 ok.2
  obtain ⟨p,hp,ha⟩ := Set.not_disjoint_iff.mp touch
  obtain ⟨S,ps,off,diag,cost⟩ := realize_hull pos.le ha
  refine ⟨S, ⟨ps, fun i => (diag i).trans (congrFun hp.1 i)⟩, off, ?_⟩
  intro T hT
  refine le_trans ?_ (csInf_le below (show worstSubsetVariance T ∈ vals from ⟨T,hT,rfl⟩))
  apply sup'_le
  intro s _
  exact (cost s).le.trans (hp.2 s)

end

end SubsetOpt
end

theorem OMA.solution : type_of% @OMA.S_finance_worst_subset_variance.main := by
  exact @SubsetOpt.optimal
